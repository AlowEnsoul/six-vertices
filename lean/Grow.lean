import Merge
namespace Gaps
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
inductive Mark where
  | hi | mid | lo
def Mark.p : Mark → Int | .hi => 1 | _ => 0
def Mark.z : Mark → Int | .mid => 1 | _ => 0
def Mark.sign (a : Mark) := 2*a.p+a.z-1

theorem edgeGain (n p q z s : Int) (hp : q ≤ p) (h : p+q+z ≤ s) (hs : 2*(s+1) ≤ n)
    (l : Int) (w : 0 ≤ p-q+l) :
    (2*p+z-s+l)*(n-2*(s+1)) ≤ (p-q+l)*(n-2*(p+q+z+1)) := by
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_right (show 2*p+z-s+l ≤ p-q+l by omega) (by omega))
    (Int.mul_le_mul_of_nonneg_left (by omega) w)

theorem certGrow {n p z s c : Int} {L : Prop} (a : Mark)
    (g : Cert n p z s c L) (empty : s=0 → L)
    (hs : 2*(s+1) ≤ n) :
    Cert n (p+a.p) (z+a.z) (s+1)
      (c+(2*p+z-s+a.sign)*(n-2*(s+1))) L := by
  obtain ⟨hp,hz,q,hq,hpq,hqs,hc,hl⟩ := g
  let v := n-2*(p+q+z+1)
  have hv : 0 ≤ v := by unfold v; omega
  have pass : 6*c=F n p q z → 0<p → L ∨ (2*(s+1)=n ∧ s+1 ≤ p+1) := by
    intro e h
    rcases (hl e).2 h with l|l|l
    · exact .inl l
    · exact .inr (by omega)
    · omega
  cases a with
  | hi =>
    simp only [Mark.sign,Mark.p,Mark.z,Int.add_zero]
    have w := edgeGain n p q z s hpq hqs hs (2*1-1) (by omega)
    have e : F n (p+1) q z-F n p q z-6*((p-q+(2*1-1))*(n-2*(p+q+z+1))) =
        6*(2*(q*(q+v+z+1))+z*(v+z+1)) := by unfold v F; grind
    have qn := Int.mul_nonneg hq (show 0 ≤ q+v+z+1 by omega)
    have zn := Int.mul_nonneg hz (show 0 ≤ v+z+1 by omega)
    refine ⟨by omega,hz,q,hq,by omega,by omega,by omega,?_⟩
    intro eq
    have ee : 6*c=F n p q z := by omega
    refine ⟨by omega,?_⟩
    intro pos
    by_cases h : 0 < p
    · rcases pass ee h with l|l
      · exact .inl l
      · exact .inr (.inr (by omega))
    have sz := (hl ee).1 (by omega)
    by_cases hz0 : z=0
    · exact .inl (empty (by omega))
    have := Int.mul_pos (show 0 < z by omega) (show 0 < v+z+1 by omega)
    omega
  | mid =>
    simp only [Mark.sign,Mark.p,Mark.z,Int.add_zero]
    have w := edgeGain n p q z s hpq hqs hs (2*0+1-1) (by omega)
    have e : F n p q (z+1)-F n p q z-6*((p-q+(2*0+1-1))*(n-2*(p+q+z+1))) =
        6*(q*(q+v+1)) := by unfold v F; grind
    have := Int.mul_nonneg hq (show 0 ≤ q+v+1 by omega)
    refine ⟨hp,by omega,q,hq,hpq,by omega,by omega,?_⟩
    intro eq
    have ee : 6*c=F n p q z := by omega
    constructor
    · intro h; have := (hl ee).1 h; omega
    · intro h; rcases pass ee h with l|l
      · exact .inl l
      · exact .inr (.inr l)
  | lo =>
    simp only [Mark.sign,Mark.p,Mark.z,Int.add_zero]
    by_cases h : q < p
    · have w := edgeGain n p q z s hpq hqs hs (2*0-1) (by omega)
      have e : F n p (q+1) z-F n p q z =
          6*((p-q+(2*0-1))*(n-2*(p+q+z+1))) := by unfold F; grind
      refine ⟨hp,hz,q+1,by omega,by omega,by omega,by omega,?_⟩
      intro eq
      have ee : 6*c=F n p q z := by omega
      refine ⟨by omega,?_⟩
      intro h'; rcases pass ee h' with l|l
      · exact .inl l
      · exact .inr (.inr l)
    have hw := Int.mul_le_mul_of_nonneg_right (show 2*p+z-s+(2*0-1) ≤ -1 by omega)
          (show 0 ≤ n-2*(s+1) by omega)
    rw [Int.neg_one_mul] at hw
    refine ⟨hp,hz,q,hq,hpq,by omega,by omega,?_⟩
    intro eq
    have ee : 6*c=F n p q z := by omega
    constructor
    · intro h0; have := (hl ee).1 h0; omega
    · intro h'; rcases pass ee h' with l|l
      · exact .inl l
      · exact .inr (.inr l)
end Gaps
