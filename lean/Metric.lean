import Centre
namespace Gaps
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
namespace Forest

/- All distances below are ordinary numbers of edges. For a forest use a
virtual parent. Distances between different components run through it. -/
def depth : Forest → Int
  | nil => 0
  | grow _ g => g.depth+g.size+1
  | pair l r => l.depth+r.depth
def weightedDepth : Forest → Int
  | nil => 0
  | grow a g => g.weightedDepth+g.mass+a.sign
  | pair l r => l.weightedDepth+r.weightedDepth

/- Direct sum over unordered pairs {u,v} of
   (mark u + mark v) * dist(u,v). This is the signed sum of transmissions.
   For grow, exactly the pairs with the new vertex are added. For pair,
   exactly the cross pairs are added, with distances equal to sums of depths. -/
def metric : Forest → Int
  | nil => 0
  | grow a g => g.metric+g.weightedDepth+a.sign*g.depth
  | pair l r => l.metric+r.metric+l.depth*r.mass+r.depth*l.mass+
      l.weightedDepth*r.size+r.weightedDepth*l.size

theorem massPair (l r : Forest) : (pair l r).mass = l.mass+r.mass := by
  unfold mass; simp only [p,z,size]; grind
theorem massGrow (a : Mark) (g : Forest) : (grow a g).mass = g.mass+a.sign := by
  unfold mass Mark.sign; simp only [p,z,size]; omega

theorem cutFormula (g : Forest) (n : Int) :
    g.score n = g.metric+(n-g.size)*g.weightedDepth-g.mass*g.depth := by
  induction g with
  | nil => simp [score,metric,weightedDepth,depth]
  | grow a g ih =>
    simp only [score,metric,weightedDepth,depth,massGrow,size,ih]
    grind
  | pair l r il ir =>
    simp only [score,metric,weightedDepth,depth,massPair,size,il,ir]
    grind

theorem depthNonneg (g : Forest) : 0 ≤ g.depth := by
  induction g with
  | nil => simp [depth]
  | grow a g ih => have := g.counts; simp only [depth]; omega
  | pair l r il ir => simp only [depth]; omega

-- Extract one component, keeping all other components.
inductive Pick : Forest → Mark → Forest → Forest → Prop
  | here (b : Mark) (h : Forest) : Pick (grow b h) b h nil
  | left {l b h f} (rest : Forest) : Pick l b h f → Pick (pair l rest) b h (pair f rest)
  | right {r b h f} (rest : Forest) : Pick r b h f → Pick (pair rest r) b h (pair rest f)

theorem bigChild (g : Forest) (n : Int) (bad : ¬g.centered n) :
    ∃ b h f, Pick g b h f ∧ n < 2*(h.size+1) := by
  induction g with
  | nil => exact False.elim (bad trivial)
  | grow a g => exact ⟨a,g,nil,.here _ _,Int.lt_of_not_ge bad⟩
  | pair l r il ir =>
    by_cases c : l.centered n
    · obtain ⟨b,h,f,pick,sz⟩ := ir (fun t => bad ⟨c,t⟩)
      exact ⟨b,h,pair l f,.right l pick,sz⟩
    · obtain ⟨b,h,f,pick,sz⟩ := il c
      exact ⟨b,h,pair f r,.left r pick,sz⟩

theorem parts {g b h f} (e : Pick g b h f) (n : Int) :
    g.size=h.size+1+f.size ∧ g.p=h.p+b.p+f.p ∧ g.z=h.z+b.z+f.z ∧
    g.depth=h.depth+h.size+1+f.depth ∧
    g.score n=h.score n+(h.mass+b.sign)*(n-2*(h.size+1))+f.score n := by
  induction e with
  | here b h => simp [size,p,z,depth,score]
  | left r e ih | right r e ih => simp only [size,p,z,depth,score]; omega
end Forest

structure Tree where
  root : Mark
  kids : Forest

namespace Tree
open Forest
def whole (T : Tree) := grow T.root T.kids

-- An elementary move changes the choice of root across one edge.
-- The reverse orientation puts the old root above all the other siblings.
inductive Reroot : Tree → Tree → Prop
  | refl (t) : Reroot t t
  | step {a g b h f t} : Pick g b h f →
      Reroot ⟨b,pair h (grow a f)⟩ t → Reroot ⟨a,g⟩ t

def IsPath (t : Tree) : Prop :=
  ∃ u, Reroot t u ∧ u.kids.arms ∧ u.kids.deg ≤ 2

theorem centeredCopy (t : Tree) (n : Int) (size : t.whole.size=n)
    (balanced : t.whole.mass=0) :
    ∃ u, Reroot t u ∧ u.kids.centered n ∧ u.whole.size=n ∧
      u.whole.p=t.whole.p ∧ u.whole.z=t.whole.z ∧
      u.kids.score n=t.kids.score n := by
  by_cases ok : t.kids.centered n
  · exact ⟨t,.refl t,ok,size,rfl,rfl,rfl⟩
  obtain ⟨b,h,f,pick,large⟩ := bigChild t.kids n ok
  obtain ⟨s1,p1,z1,d1,c1⟩ := parts pick n
  let u : Tree := ⟨b,pair h (grow t.root f)⟩
  have sn : t.kids.size+1=n := size
  have su : u.whole.size=n := by simp only [u,whole,Forest.size]; omega
  have pu : u.whole.p=t.whole.p := by simp only [u,whole,p]; omega
  have zu : u.whole.z=t.whole.z := by simp only [u,whole,z]; omega
  have bu : u.whole.mass=0 := by unfold mass at balanced ⊢; omega
  have smaller : u.kids.depth.toNat < t.kids.depth.toNat := by
    have := h.depthNonneg; have := f.depthNonneg
    have := f.counts
    simp only [u,depth]
    omega
  have ce : u.kids.score n=t.kids.score n := by
    have neg : f.mass+t.root.sign= -(h.mass+b.sign) := by
      simp only [whole,massGrow] at balanced
      unfold mass Mark.sign at balanced ⊢; omega
    have neg2 : n-2*(f.size+1)= -(n-2*(h.size+1)) := by omega
    simp only [u,score,c1,neg,neg2]; grind
  obtain ⟨v,mv,vc,vs,vp,vz,ve⟩ := centeredCopy u n su bu
  exact ⟨v,.step pick mv,vc,vs,vp.trans pu,vz.trans zu,ve.trans ce⟩
termination_by t.kids.depth.toNat
decreasing_by exact smaller

theorem allTrees (t : Tree) (n k : Int) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (range : 2*k ≤ n) (size : t.whole.size=n)
    (top : t.whole.p=k) (balanced : t.whole.mass=0) :
    4*t.whole.metric ≤ target n k ∧
    (4*t.whole.metric = target n k → 2 ≤ k → (n≠6 ∨ k≠3) → t.IsPath) := by
  obtain ⟨u,mv,ok,su,pu,zu,ce⟩ := centeredCopy t n size balanced
  have h1 : t.whole.metric = t.kids.score n := by
    have cc := t.whole.cutFormula n
    rw [size,balanced] at cc
    have z0 : t.kids.mass+t.root.sign=0 := by rw [← massGrow]; exact balanced
    simp only [whole,score,z0,Int.zero_mul,Int.sub_self,Int.sub_zero,Int.add_zero] at cc
    exact cc.symm
  have h2 : 2*k+u.whole.z=n := by unfold mass at balanced; omega
  simp only [whole,z] at h2
  have main := centeredResult n k u.root u.kids hn su (pu.trans top) (by omega) ok
  rw [h1,← ce]
  refine ⟨main.1,?_⟩
  intro eq kl exc
  exact ⟨u,mv,main.2 eq ⟨kl,range,exc⟩⟩
end Tree
end Gaps
