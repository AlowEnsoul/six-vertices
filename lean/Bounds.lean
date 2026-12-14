import Std
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Gaps

-- Six times the optimal marked-chain value, for p plus, q minus, z neutral.
def F (n p q z : Int) :=
  6*p*(p+z)*(n-2*p-z) + (p-q)*(p-q-1)*(3*(2*(2*p+z)-n)-4*(p-q)+2)

def B (n k p z : Int) :=
  p*((n-k)*(n-k)-(n-k)%2) + (p+z)*(k*k-k%2)

def target (n k : Int) :=
  k*((n-k)*(n-k)-(n-k)%2) + (n-k)*(k*k-k%2)

-- A branch bound is tight only at these two integer thresholds.
def Near (n k p z : Int) : Prop :=
  (2*p-k)*(2*p-k) = k%2 ∧
  (2*(p+z)-(n-k))*(2*(p+z)-(n-k)) = (n-k)%2

theorem sq (i : Int) : 0 ≤ i*i := by
  rcases Int.le_total 0 i with h|h
  · exact Int.mul_nonneg h h
  · have hi := Int.mul_nonneg (a := -i) (b := -i) (by omega) (by omega)
    grind

theorem parity (i j : Int) : j%2 ≤ (2*i-j)*(2*i-j) := by
  by_cases h : 2*i-j = 0
  · rw [h]; omega
  have hh : 0 < (2*i-j)*(2*i-j) := by
    rcases Int.le_total 0 (2*i-j) with h'|h'
    · exact Int.mul_pos (by omega) (by omega)
    · have hh' := Int.mul_pos (a := -(2*i-j)) (b := -(2*i-j)) (by omega) (by omega)
      grind
  omega

theorem auxDual (p t a b e f d h : Int)
    (hp : 0 ≤ p) (ht : p ≤ t) (hd : 0 ≤ d) (hdp : d ≤ p)
    (hh : 0 ≤ h) (hs : a+b = 2*d-h)
    (he : e ≤ 1) (hf : f ≤ 1)
    (ha : 0 ≤ a*a-e) (hb : 0 ≤ b*b-f) :
    let V := 3*(p*(a*a-e)+t*(b*b-f))
    let R := 2*d*(d-1)*(3*(a+b)-4*d+2)
    R ≤ V ∧ (R = V → 0 < p → a*a=e ∧ b*b=f) := by
  dsimp only
  have hpA := Int.mul_nonneg hp ha
  have htB := Int.mul_nonneg (Int.le_trans hp ht) hb
  by_cases hw : 2*d*(d-1)*(3*(a+b)-4*d+2) ≤ 0
  · refine ⟨by omega, ?_⟩
    intro eq hpos
    constructor
    · apply Classical.byContradiction; intro hz
      have hh' := Int.mul_pos hpos (show 0 < a*a-e by omega)
      omega
    · apply Classical.byContradiction; intro hz
      have hh' := Int.mul_pos (show 0 < t by omega) (show 0 < b*b-f by omega)
      omega
  have hd2 : 2 ≤ d := by
    apply Classical.byContradiction; intro hn
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with h0|h1 <;> simp_all
  have pos : 0 < 4*(d-2)*(d+2)+3*((h-2)*(h-2)) := by
    have ss := sq (h-2)
    by_cases h2 : d = 2
    · subst d
      have hn : h ≠ 2 := by intro heq; subst h; omega
      rcases Int.le_total 0 (h-2) with h1|h1
      · have hhh := Int.mul_pos (a:=h-2) (b:=h-2) (by omega) (by omega)
        omega
      · have hhh := Int.mul_pos (a:=-(h-2)) (b:=-(h-2)) (by omega) (by omega)
        grind
    · have := Int.mul_pos (a:=4*(d-2)) (b:=d+2) (by omega) (by omega)
      omega
  have alg : 6*((a*a-e)+(b*b-f)) - 4*(d-1)*(3*(a+b)-4*d+2)
             = 3*((a-b)*(a-b)) + 6*(2-e-f) + 4*(d-2)*(d+2) + 3*((h-2)*(h-2)) := by
    have : h = 2*d-(a+b) := by omega
    rw [this]; grind
  have ss := sq (a-b)
  have hs' : 0 < 6*((a*a-e)+(b*b-f)) - 4*(d-1)*(3*(a+b)-4*d+2) := by omega
  have hgain := Int.mul_pos (show 0 < d by omega) hs'
  have h1 := Int.mul_nonneg (show 0 ≤ p-d by omega) ha
  have h2 := Int.mul_nonneg (show 0 ≤ t-d by omega) hb
  have hl : 2*d*(d-1)*(3*(a+b)-4*d+2) < 3*(p*(a*a-e)+t*(b*b-f)) := by
    have alg2 : 2*(3*(p*(a*a-e)+t*(b*b-f)) - 2*d*(d-1)*(3*(a+b)-4*d+2))
        = d*(6*((a*a-e)+(b*b-f)) - 4*(d-1)*(3*(a+b)-4*d+2)) +
          6*((p-d)*(a*a-e)+(t-d)*(b*b-f)) := by grind
    omega
  omega

theorem dual (n k p q z : Int) (hq : 0 ≤ q) (hz : 0 ≤ z) (hp : q ≤ p)
    (small : 2*(p+q+z) ≤ n) :
    2*F n p q z ≤ 3*B n k p z ∧
    (2*F n p q z = 3*B n k p z → 0 < p → Near n k p z) := by
  have h := auxDual p (p+z) (2*(p+z)-(n-k)) (2*p-k) ((n-k)%2) (k%2)
    (p-q) (n-2*(p+q+z)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by have := parity (p+z) (n-k); omega) (by have := parity p k; omega)
  dsimp only at h
  have he : 3*B n k p z-2*F n p q z =
    3*(p*((2*(p+z)-(n-k))*(2*(p+z)-(n-k))-(n-k)%2)+(p+z)*((2*p-k)*(2*p-k)-k%2))
    -2*(p-q)*(p-q-1)*(3*((2*(p+z)-(n-k))+(2*p-k))-4*(p-q)+2) := by
    unfold B F; grind
  refine ⟨by omega, ?_⟩
  intro h1 h2
  exact (h.2 (by omega) h2).symm
end Gaps
