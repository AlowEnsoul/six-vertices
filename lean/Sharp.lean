import Metric
namespace Gaps
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
open Forest

-- Existence of a chain with a prescribed order of its labels.
def Chain (n i j w : Int) : Prop := ∃ g : Forest,
  g.single ∧ g.size=i+j+w ∧ g.p=i ∧ g.z=w ∧ 6*g.score n=F n i j w

theorem chainHigh (n : Int) (i : Nat) : Chain n i 0 0 := by
  induction i with
  | zero => exact ⟨nil,trivial,by simp [size],rfl,rfl,by simp [score,F]⟩
  | succ i ih =>
    obtain ⟨g,l,s,a,b,c⟩ := ih
    refine ⟨grow .hi g,l,?_,?_,?_,?_⟩
    · simp only [size]; omega
    · simp [p,Mark.p,a]
    · simp [z,Mark.z,b]
    · simp only [score,mass,Mark.sign,Mark.z,Mark.p,s,a,b,Int.natCast_succ]
      unfold F at c ⊢; grind

theorem chainMid (n : Int) (i w : Nat) : Chain n i 0 w := by
  induction w with
  | zero => exact chainHigh n i
  | succ w ih =>
    obtain ⟨g,l,s,a,b,c⟩ := ih
    refine ⟨grow .mid g,l,?_,?_,?_,?_⟩
    · simp only [size]; omega
    · simp [p,Mark.p,a]
    · simp [z,Mark.z,b]
    · simp only [score,mass,Mark.sign,Mark.z,Mark.p,s,a,b,Int.natCast_succ]
      unfold F at c ⊢; grind

theorem chainLow (n : Int) (i j w : Nat) : Chain n i j w := by
  induction j with
  | zero => exact chainMid n i w
  | succ j ih =>
    obtain ⟨g,l,s,a,b,c⟩ := ih
    refine ⟨grow .lo g,l,?_,?_,?_,?_⟩
    · simp only [size]; omega
    · simp [p,Mark.p,a]
    · simp [z,Mark.z,b]
    · simp only [score,mass,Mark.sign,Mark.z,Mark.p,s,a,b,Int.natCast_succ]
      unfold F at c ⊢; grind

theorem chain (n i j w : Int) (a : 0≤i) (b : 0≤j) (c : 0≤w) : Chain n i j w := by
  have h := chainLow n i.toNat j.toNat w.toNat
  rw [Int.toNat_of_nonneg a,Int.toNat_of_nonneg b,Int.toNat_of_nonneg c] at h
  exact h

theorem singleArm (g : Forest) (h : g.single) : g.arms ∧ g.deg ≤ 1 := by
  induction g with
  | nil => simp [arms,deg]
  | grow a g => exact ⟨h,Int.le_refl 1⟩
  | pair l r il ir =>
    have := counts l; have := counts r
    simp only [arms,deg]
    rcases h with ⟨e,s⟩|⟨e,s⟩
    · obtain ⟨a,b⟩ := il (l.tiny (by omega))
      obtain ⟨c,d⟩ := ir s
      exact ⟨⟨a,c⟩,by omega⟩
    · obtain ⟨a,b⟩ := il s
      obtain ⟨c,d⟩ := ir (r.tiny (by omega))
      exact ⟨⟨a,c⟩,by omega⟩

theorem roundSquare (x i : Int) (near : -1 ≤ 2*i-x ∧ 2*i-x ≤ 1) :
    (2*i-x)*(2*i-x) = x%2 := by
  have : 2*i-x = -1 ∨ 2*i-x = 0 ∨ 2*i-x = 1 := by omega
  rcases this with h|h|h <;> rw [h] <;> omega

theorem fits (n k i j w : Int) (hd : i=j ∨ i=j+1) (near : Near n k i w) :
    2*F n i j w=3*B n k i w := by
  obtain ⟨h1,h2⟩ := near
  unfold B F
  rw [← h1,← h2]
  rcases hd with h|h <;> rw [h] <;> grind

theorem attainable (n k : Int) (hk : 1 ≤ k) (hr : 2*k ≤ n) :
    ∃ t : Tree, t.IsPath ∧ t.whole.size=n ∧ t.whole.p=k ∧ t.whole.mass=0 ∧
    4*t.whole.metric=target n k := by
  let i := (k+1)/2
  let j := k/2
  let w := (n-k+1)/2-i
  let z' := (n-k)/2-j
  have ip : 1≤i := by unfold i; omega
  have jp : 0≤j := by unfold j; omega
  have wp : 0≤w := by unfold w i; omega
  have zp : 0≤z' := by unfold z' j; omega
  have ijs : i+j=k := by unfold i j; omega
  have wz : w+z'=n-2*k := by unfold w z'; omega
  obtain ⟨l,sl,ls,lp,lz,lc⟩ := chain n i (i-1) w (by omega) (by omega) wp
  obtain ⟨r,sr,rs,rp,rz,rc⟩ := chain n j j z' jp jp zp
  let t : Tree := ⟨.lo,pair l r⟩
  have le := singleArm _ sl
  have re := singleArm _ sr
  have path : t.IsPath := ⟨t,.refl _,⟨le.1,re.1⟩,by simp only [t,deg]; omega⟩
  have ts : t.whole.size=n := by simp only [t,Tree.whole,size]; omega
  have tp : t.whole.p=k := by simp only [t,Tree.whole,p,Mark.p]; omega
  have tm : t.whole.mass=0 := by simp only [mass,t,Tree.whole,p,z,size,Mark.p,Mark.z]; omega
  refine ⟨t,path,ts,tp,tm,?_⟩
  have cl := fits n k i (i-1) w (by omega)
    ⟨roundSquare _ _ (by unfold i; omega),roundSquare _ _ (by unfold w; omega)⟩
  have cr := fits n k j j z' (by omega)
    ⟨roundSquare _ _ (by unfold j; omega),roundSquare _ _ (by unfold z'; omega)⟩
  have cap : B n k i w+B n k j z'=target n k := by
    have : j=k-i := by omega
    have : z'=n-2*k-w := by omega
    rw [show j=k-i by omega,show z'=n-2*k-w by omega]
    unfold B target; grind
  have cc := t.whole.cutFormula n
  rw [ts,tm] at cc
  have zz : t.kids.mass+t.root.sign=0 := by rw [← massGrow]; exact tm
  have tc : t.whole.metric=l.score n+r.score n := by
    simp only [Tree.whole,score,zz,Int.zero_mul,Int.sub_self,Int.sub_zero,Int.add_zero] at cc
    exact cc.symm
  omega
end Gaps
