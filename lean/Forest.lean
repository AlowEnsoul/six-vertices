import Grow
namespace Gaps
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
/- An unordered rooted forest with an explicit bracketing of disjoint union.
   grow attaches a new parent to every root, returning one tree.
   The edge to an ambient parent is included in the score of each component. -/
inductive Forest where
  | nil
  | grow (a : Mark) (children : Forest)
  | pair (l r : Forest)
namespace Forest
def size : Forest → Int
  | nil => 0
  | grow _ g => g.size+1
  | pair l r => l.size+r.size
def p : Forest → Int
  | nil => 0
  | grow a g => g.p+a.p
  | pair l r => l.p+r.p
def z : Forest → Int
  | nil => 0
  | grow a g => g.z+a.z
  | pair l r => l.z+r.z
def mass (g : Forest) := 2*g.p+g.z-g.size
def score (n : Int) : Forest → Int
  | nil => 0
  | grow a g => score n g + (g.mass+a.sign)*(n-2*(g.size+1))
  | pair l r => score n l + score n r
def deg : Forest → Int
  | nil => 0
  | grow _ _ => 1
  | pair l r => l.deg+r.deg
def single : Forest → Prop
  | nil => True
  | grow _ g => g.single
  | pair l r => (l.size=0 ∧ r.single) ∨ (r.size=0 ∧ l.single)
def arms : Forest → Prop
  | nil => True
  | grow _ g => g.single
  | pair l r => l.arms ∧ r.arms
def centered (n : Int) : Forest → Prop
  | nil => True
  | grow _ g => 2*(g.size+1) ≤ n
  | pair l r => l.centered n ∧ r.centered n
theorem counts (g : Forest) : 0 ≤ g.p ∧ 0 ≤ g.z ∧ g.p+g.z ≤ g.size ∧
    0 ≤ g.deg ∧ g.deg ≤ g.size := by
  induction g with
  | nil => simp [size,p,z,deg]
  | grow a g ih => cases a <;> simp only [size,p,z,deg,Mark.p,Mark.z] <;> omega
  | pair l r il ir => simp only [size,p,z,deg]; omega

theorem tiny (g : Forest) (h : g.size ≤ 1) : g.single := by
  induction g with
  | nil => trivial
  | grow a g ih => simp only [size] at h; exact ih (by omega)
  | pair l r il ir =>
    have := l.counts; have := r.counts
    simp only [size] at h
    by_cases el : l.size=0
    · exact .inl ⟨el,ir (by omega)⟩
    · exact .inr ⟨by omega,il (by omega)⟩

theorem zero_of_deg (g : Forest) (h : g.deg=0) : g.size=0 := by
  induction g with
  | nil => rfl
  | grow a g => simp [deg] at h
  | pair l r il ir =>
    have := l.counts; have := r.counts
    simp only [deg] at h
    simp only [size,il (by omega),ir (by omega),Int.add_zero]

theorem zero_score (g : Forest) (n : Int) (h : g.size=0) : g.score n=0 := by
  induction g with
  | nil => rfl
  | grow a g => have := g.counts; simp only [size] at h; omega
  | pair l r il ir =>
    have := l.counts; have := r.counts
    simp only [size] at h
    simp only [score,il (by omega),ir (by omega),Int.add_zero]

theorem certificate (g : Forest) (n : Int)
    (sm : 2*g.size ≤ n)
    (room : g.deg ≥ 2 → 2*g.size+2 ≤ n) :
    Cert n g.p g.z g.size (g.score n) g.single := by
  induction g with
  | nil =>
    simp only [size,p,z,score,single]
    exact ⟨by decide,by decide,0,by decide,by decide,by decide,by simp [F],by simp⟩
  | grow a g ih =>
    simp only [size] at sm
    exact certGrow a (ih (by omega) (by omega)) (fun h => tiny g (by omega)) sm
  | pair l r il ir =>
    have hl := l.counts; have hr := r.counts
    simp only [size,deg] at sm room
    by_cases lh : l.size=0
    · have ll : l.p=0 ∧ l.z=0 := by omega
      have le := zero_score l n lh
      have cr := ir (by omega) (by omega)
      simp only [p,z,size,score,single,lh,le,ll.1,ll.2,Int.zero_add]
      unfold Cert at cr ⊢
      grind
    by_cases rh : r.size=0
    · have rr : r.p=0 ∧ r.z=0 := by omega
      have re := zero_score r n rh
      have cl := il (by omega) (by omega)
      simp only [p,z,size,score,single,rh,re,rr.1,rr.2,Int.add_zero]
      unfold Cert at cl ⊢
      grind
    have dl : 0 < l.deg := by
      apply Classical.byContradiction; intro h; exact lh (zero_of_deg l (by omega))
    have dr : 0 < r.deg := by
      apply Classical.byContradiction; intro h; exact rh (zero_of_deg r (by omega))
    exact certMerge (il (by omega) (by omega)) (ir (by omega) (by omega)) (by omega)
end Forest
end Gaps
