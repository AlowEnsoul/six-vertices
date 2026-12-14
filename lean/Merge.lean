import Bounds
namespace Gaps
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false

theorem merge (n p q z r u h : Int) (hq : 0 ≤ q) (hp : q ≤ p) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hr : u ≤ r) (hh : 0 ≤ h)
    (hs : 2*(p+q+z+r+u+h)+2 ≤ n) :
    F n p q z + F n r u h ≤ F n (p+r) (q+u) (z+h) ∧
    (F n p q z + F n r u h = F n (p+r) (q+u) (z+h) →
     0 < p+r → 0 < p+z → 0 < r+h →
     q=0 ∧ z=0 ∧ u=0 ∧ h=0 ∧ 2*(p+r)+2=n) := by
  let v := n-2*(p+q+z+r+u+h)-2
  have hv : 0 ≤ v := by unfold v; omega
  have he : F n (p+r) (q+u) (z+h) - F n p q z - F n r u h =
      6*(2*(p*(u*(u+1)))+2*(r*(q*(q+1))) + p*(h*h)+r*(z*z)
          +h*(2*(p*u)+p+q*(q+1))+z*(2*(r*q)+r+u*(u+1))
          +v*(p*r+(p-q)*u+q*r+p*h+r*z)) := by unfold v F; grind
  have pp : 0 ≤ p := by omega
  have rr : 0 ≤ r := by omega
  have a := Int.mul_nonneg hu (show 0 ≤ u+1 by omega)
  have b := Int.mul_nonneg hq (show 0 ≤ q+1 by omega)
  have a1 := Int.mul_nonneg pp a
  have b1 := Int.mul_nonneg rr b
  have c := Int.mul_nonneg pp (sq h)
  have d := Int.mul_nonneg rr (sq z)
  have e := Int.mul_nonneg pp hu
  have f := Int.mul_nonneg rr hq
  have g := Int.mul_nonneg hh (show 0 ≤ 2*(p*u)+p+q*(q+1) by omega)
  have i := Int.mul_nonneg hz (show 0 ≤ 2*(r*q)+r+u*(u+1) by omega)
  have j := Int.mul_nonneg pp rr
  have j1 := Int.mul_nonneg (show 0 ≤ p-q by omega) hu
  have j2 := Int.mul_nonneg hq rr
  have j3 := Int.mul_nonneg pp hh
  have j4 := Int.mul_nonneg rr hz
  have t := Int.mul_nonneg hv (show 0 ≤ p*r+(p-q)*u+q*r+p*h+r*z by omega)
  refine ⟨by omega, ?_⟩
  intro eq tot lpos rpos
  have ph : p=0 ∨ h=0 := by
    by_cases hp0 : p=0
    · exact .inl hp0
    by_cases hh0 : h=0
    · exact .inr hh0
    have := Int.mul_pos (show 0 < h by omega) (show 0 < 2*(p*u)+p+q*(q+1) by omega)
    omega
  have rz : r=0 ∨ z=0 := by
    by_cases hr0 : r=0
    · exact .inl hr0
    by_cases hz0 : z=0
    · exact .inr hz0
    have := Int.mul_pos (show 0 < z by omega) (show 0 < 2*(r*q)+r+u*(u+1) by omega)
    omega
  have ppos : 0 < p := by omega
  have rpos' : 0 < r := by omega
  have qe : q=0 := by
    by_cases h0 : q=0
    · exact h0
    have := Int.mul_pos rpos' (Int.mul_pos (show 0 < q by omega) (show 0 < q+1 by omega))
    omega
  have ue : u=0 := by
    by_cases h0 : u=0
    · exact h0
    have := Int.mul_pos ppos (Int.mul_pos (show 0 < u by omega) (show 0 < u+1 by omega))
    omega
  have ve : v=0 := by
    by_cases h0 : v=0
    · exact h0
    have jpos := Int.mul_pos ppos rpos'
    have := Int.mul_pos (show 0 < v by omega) (show 0 < p*r+(p-q)*u+q*r+p*h+r*z by omega)
    omega
  unfold v at ve
  omega

-- Merging gives a certificate with at most the available number of minuses.
-- Its last clause keeps track of the equality cases. L means a single chain.
def Cert (n p z s c : Int) (L : Prop) : Prop :=
  0 ≤ p ∧ 0 ≤ z ∧ ∃ q : Int, 0 ≤ q ∧ q ≤ p ∧ p+q+z ≤ s ∧
   6*c ≤ F n p q z ∧ (6*c = F n p q z →
    (p=0 → s=z ∨ (2*s=n ∧ s=z+1)) ∧
    (0<p → L ∨ (2*s+2=n ∧ p=s) ∨ (2*s=n ∧ s≤p+1)))

theorem certMerge {n p z s c r h t e : Int} {L M : Prop}
    (left : Cert n p z s c L) (right : Cert n r h t e M)
    (hs : 2*(s+t)+2 ≤ n) :
    Cert n (p+r) (z+h) (s+t) (c+e) ((s=0 ∧ M) ∨ (t=0 ∧ L)) := by
  obtain ⟨hp,hz,q,hq,hpq,hqs,hc,hl⟩ := left
  obtain ⟨hr,hh,u,hu,hru,hut,he,hm⟩ := right
  have g := merge n p q z r u h hq hpq hz hu hru hh (by omega)
  refine ⟨by omega,by omega,q+u,by omega,by omega,by omega,by omega,?_⟩
  intro eq
  have hl' := hl (by omega)
  have hm' := hm (by omega)
  constructor
  · intro h0; have := hl'.1 (by omega); have := hm'.1 (by omega); omega
  intro pos
  by_cases l : s=0
  · have mm := hm'.2 (by omega)
    rcases mm with m1|m1|m1
    · exact .inl (.inl ⟨l,m1⟩)
    · exact .inr (.inl (by omega))
    · omega
  by_cases r0 : t=0
  · have ll := hl'.2 (by omega)
    rcases ll with l1|l1|l1
    · exact .inl (.inr ⟨r0,l1⟩)
    · exact .inr (.inl (by omega))
    · omega
  have := g.2 (by omega) pos (by have := hl'.1; omega) (by have := hm'.1; omega)
  exact .inr (.inl (by omega))
end Gaps
