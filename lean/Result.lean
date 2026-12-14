import Sharp
namespace Gaps
open Forest
set_option maxHeartbeats 2500000

/- Independent, local characterization of the path shape:
   at the chosen root there are at most two arms,
   and each descendant has at most one child. -/
theorem oneArm (f : Forest) (a : f.arms) (d : f.deg≤1) : f.single := by
  induction f with
  | nil => trivial
  | grow l g => exact a
  | pair l r il ir =>
    have := counts l; have := counts r
    simp only [deg] at d
    by_cases h : l.deg=0
    · exact .inl ⟨zero_of_deg l h,ir a.2 (by omega)⟩
    · exact .inr ⟨zero_of_deg r (by omega),il a.1 (by omega)⟩

theorem pickedArms {g b h f} (e : Pick g b h f) :
    g.deg=1+f.deg ∧ (g.arms ↔ h.single ∧ f.arms) := by
  induction e with
  | here => simp [deg,arms]
  | left _ _ ih | right _ _ ih =>
    simp only [deg,arms]; exact ⟨by omega,by grind⟩

theorem pathLocal (t : Tree) : t.IsPath ↔ t.kids.arms ∧ t.kids.deg ≤ 2 := by
  constructor
  · rintro ⟨u,mv,hu⟩
    induction mv with
    | refl => exact hu
    | @step a g b h f u pick _ ih =>
      have prev := ih hu
      simp only [deg,arms] at prev
      have ⟨dd,ar⟩ := pickedArms pick
      have ff := singleArm f prev.1.2
      exact ⟨ar.mpr ⟨oneArm h prev.1.1 (by omega),ff.1⟩,by change g.deg ≤ 2; omega⟩
  · exact fun h => ⟨t,.refl t,h⟩

def legal (n k : Int) (t : Tree) : Prop :=
  t.whole.size=n ∧ t.whole.p=k ∧ t.whole.mass=0

def six311 : Tree :=
  ⟨.lo,pair (grow .hi nil) (pair (grow .hi nil) (grow .lo (grow .lo (grow .hi nil))))⟩
def six221 : Tree :=
  ⟨.lo,pair (grow .hi nil) (pair (grow .lo (grow .hi nil)) (grow .lo (grow .hi nil)))⟩

theorem examples :
    (legal 6 3 six311 ∧ 4*six311.whole.metric=target 6 3 ∧ ¬six311.IsPath) ∧
    (legal 6 3 six221 ∧ 4*six221.whole.metric=target 6 3 ∧ ¬six221.IsPath) := by
  have a : ¬six311.IsPath := fun h => absurd ((pathLocal _).mp h).2 (by decide)
  have b : ¬six221.IsPath := fun h => absurd ((pathLocal _).mp h).2 (by decide)
  exact ⟨⟨⟨by decide,by decide,by decide⟩,by decide,a⟩,
    ⟨⟨by decide,by decide,by decide⟩,by decide,b⟩⟩

-- No bound on n. Maximum in the equivalent signed formulation.
theorem sharp (n k : Int) (hk : 1≤k) (hr : 2*k≤n) :
    (∀ t : Tree, legal n k t → 4*t.whole.metric ≤ target n k) ∧
    (∃ t : Tree, legal n k t ∧ t.IsPath ∧ 4*t.whole.metric=target n k) := by
  constructor
  · intro t ht
    exact (t.allTrees n k (by omega) hk hr ht.1 ht.2.1 ht.2.2).1
  · obtain ⟨t,pa,s,p,m,e⟩ := attainable n k hk hr
    exact ⟨t,⟨s,p,m⟩,pa,e⟩

-- Exactly which ranks k >= 2 force the underlying tree to be a path?
theorem rigidity (n k : Int) (hk : 2≤k) (hr : 2*k≤n) :
    (∀ t : Tree, legal n k t → 4*t.whole.metric=target n k →
       (t.kids.arms ∧ t.kids.deg ≤ 2)) ↔ (n≠6 ∨ k≠3) := by
  constructor
  · intro h
    by_cases he : n=6 ∧ k=3
    · obtain ⟨rfl,rfl⟩ := he
      have ex := examples.1
      exact False.elim (ex.2.2 ((pathLocal _).mpr (h _ ex.1 ex.2.1)))
    · omega
  · intro h t ht eq
    exact (pathLocal _).mp ((t.allTrees n k (by omega) (by omega) hr ht.1 ht.2.1 ht.2.2).2 eq hk h)
end Gaps

#print axioms Gaps.sharp
#print axioms Gaps.rigidity
#print axioms Gaps.examples
#print axioms Gaps.Tree.allTrees
#print axioms Gaps.pathLocal
