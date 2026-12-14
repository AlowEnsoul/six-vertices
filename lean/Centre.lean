import Forest
namespace Gaps
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def regular (n k : Int) := 2 ≤ k ∧ 2*k ≤ n ∧ (n ≠ 6 ∨ k ≠ 3)

theorem smallSquare (x : Int) (h : x*x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  have := sq (x-2)
  have := sq (x+2)
  by_cases hi : 1 < x
  · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ x by omega) (show 0 ≤ x by omega)
    have he : x*2 = 2*x := by grind
    omega
  by_cases lo : x < -1
  · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ -x by omega) (show 0 ≤ -x by omega)
    have he : (-x)*2 = -(2*x) := by grind
    have hf : (-x)*(-x)=x*x := by grind
    omega
  omega

theorem branchResult (n k p z s c : Int) (L : Prop)
    (hc : Cert n p z s c L) (sm : 2*s ≤ n) (pos : 1 ≤ s) (tiny : s≤2 → L) :
    4*c ≤ B n k p z ∧
    (4*c=B n k p z → regular n k → L ∧ n+1 ≤ 3*(2*p+z)) := by
  obtain ⟨hp,hz,q,hq,hl,hqs,cap,eq⟩ := hc
  have d := dual n k p q z hq hz hl (by omega)
  refine ⟨by omega, ?_⟩
  intro he hr
  unfold regular at hr
  have e := eq (by omega)
  have pp : 0 < p := by
    by_cases h : p=0
    · have ez := e.1 h
      have zpos : 0 < z := by omega
      have kk := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (show 0 ≤ k by omega)
      have hkk : k*2=2*k := by grind
      have j := Int.mul_pos zpos (show 0 < k*k-k%2 by omega)
      have q0 : q=0 := by omega
      have f0 : F n p q z = 0 := by simp [F,h,q0]
      have b0 : B n k p z = z*(k*k-k%2) := by simp [B,h]
      omega
    · omega
  have ne := d.2 (by omega) pp
  unfold Near at ne
  have m1 := smallSquare (2*p-k) (by omega)
  have m2 := smallSquare (2*(p+z)-(n-k)) (by omega)
  constructor
  · by_cases hh : s≤2
    · exact tiny hh
    rcases e.2 pp with h|h|h
    · exact h
    · omega
    · omega
  · omega

namespace Forest

theorem total (n k : Int) (g : Forest) (center : g.centered n) :
    4*g.score n ≤ B n k g.p g.z ∧
    (4*g.score n=B n k g.p g.z → regular n k →
     g.arms ∧ g.deg*(n+1) ≤ 3*(2*g.p+g.z)) := by
  induction g with
  | nil => simp [B,score,p,z,deg,arms]
  | grow a f =>
    have := counts f
    have hs : 2*(grow a f).size ≤ n := center
    have hc := certificate (grow a f) n hs (by simp [deg])
    have br := branchResult n k _ _ _ _ _ hc hs (by simp only [size]; omega)
      (fun h => tiny f (by simp only [size] at h; omega))
    refine ⟨br.1,?_⟩
    intro eq hr
    simp only [deg,Int.one_mul]
    exact br.2 eq hr
  | pair l r il ir =>
    have a := il center.1
    have b := ir center.2
    have add : B n k (l.p+r.p) (l.z+r.z) = B n k l.p l.z+B n k r.p r.z := by unfold B; grind
    simp only [score,p,z,add,deg,arms,Int.add_mul]
    refine ⟨by omega,?_⟩
    intro eq hr
    have u := a.2 (by omega) hr
    have v := b.2 (by omega) hr
    exact ⟨⟨u.1,v.1⟩,by omega⟩

-- The root may have any mark. For k >= 2 equality forces a negative root.
theorem centeredResult (n k : Int) (root : Mark) (g : Forest)
    (hn : 2 ≤ n) (sz : g.size+1=n) (pos : g.p+root.p=k)
    (bal : 2*k+g.z+root.z=n) (center : g.centered n) :
    4*g.score n ≤ target n k ∧
    (4*g.score n=target n k → regular n k → g.arms ∧ g.deg ≤ 2) := by
  have a := total n k g center
  have h1 := parity 0 k
  have h2 := parity 0 (n-k)
  have k0 : 0 ≤ k*k-k%2 := by grind
  have l0 : 0 ≤ (n-k)*(n-k)-(n-k)%2 := by grind
  have br : 0 ≤ B n k root.p root.z := by
    cases root <;> simp only [B,Mark.p,Mark.z,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add] <;> omega
  have b : B n k g.p g.z + B n k root.p root.z = target n k := by
    have hp : g.p = k-root.p := by omega
    have hz : g.z = n-2*k-root.z := by omega
    rw [hp,hz]; unfold B target; grind
  refine ⟨by omega,?_⟩
  intro eq hr
  obtain ⟨ar,dg⟩ := a.2 (by omega) hr
  have rp : 0 ≤ root.p := by cases root <;> decide
  have rz : 0 ≤ root.z := by cases root <;> decide
  refine ⟨ar,?_⟩
  by_cases h : 3 ≤ g.deg
  · have j := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ n+1 by omega)
    omega
  · omega

end Forest
end Gaps
