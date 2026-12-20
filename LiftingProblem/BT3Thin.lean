module
public import LiftingProblem.BT3FiberShape

/-! # B. The head of every invariant subspace is a single line -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {R D V : Type u} [Ring R] [Ring D] [Algebra k R] [Algebra k D]
  [AddCommGroup V] [Module k V]

variable {l : R →ₐ[k] Module.End k V} {d : D →ₐ[k] Module.End k V}
  {P Q : Submodule k V}

variable {W : Type u} [AddCommGroup W] [Module k W]
  {g : R →ₐ[k] Module.End k W} {u : D →ₐ[k] Module.End k W}

theorem Test.of_slice {n b : ℕ} (p : Slice l d g u) (t : Test g u n b) : Test l d n b := by
  obtain ⟨Z,S,_,_,_,_,_,_,a,c,v,h,e⟩ := t
  refine ⟨Z,S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    a,c,fun x i j ↦ p.inc (v x i j),h,fun r s x y m ↦ e r s x y ?_⟩
  intro i j
  have w := congrArg p.proj (m i j)
  simp only [map_sum,p.left,p.right] at w
  exact w

theorem Test.of_sub {n b : ℕ} (a : Invariant l P) (h : Invariant d P)
    (t : Test (subAct a) (subAct h) n b) : Test l d n b :=
  let ⟨Q,e⟩ := P.exists_isCompl
  t.of_slice (l := l) (d := d) (g := subAct a) (u := subAct h)
    ⟨P.subtype,P.projectionOnto Q e,fun r x ↦
      Submodule.projectionOnto_apply_of_mem_left e (a r _ x.property),fun s x ↦
      Submodule.projectionOnto_apply_of_mem_left e (h s _ x.property)⟩

theorem Test.of_quot {n b : ℕ} (a : Invariant l P) (h : Invariant d P) (e : IsCompl Q P)
    (t : Test (quotAct a e) (quotAct h e) n b) : Test l d n b :=
  t.of_slice (l := l) (d := d)
    ⟨Q.subtype,Q.projectionOnto P e,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

def Limit (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) :=
  ∀ b, Test l d (2*finrank k D) (b*finrank k D) →
    b < 4 * finrank k (Head R) * finrank k D

theorem Limit.sub (t : Limit l d) (a : Invariant l P) (h : Invariant d P) :
    Limit (subAct a) (subAct h) :=
  fun _ s ↦ t _ (s.of_sub a h)

theorem Limit.quot (t : Limit l d) (a : Invariant l P) (h : Invariant d P) (e : IsCompl Q P) :
    Limit (quotAct a e) (quotAct h e) :=
  fun _ s ↦ t _ (s.of_quot a h e)

variable [Module.Finite k D] [Module.Finite k V]

theorem Limit.line (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) (eq : finrank k (Head R) = finrank k D)
    (z : Killed l) [Nontrivial V] : finrank k V = finrank k D :=
  (Cost.small finrank_pos (head_dvd f z) (scalar_dvd h d) (t _ (Test.single c z))).elim
    (fun r ↦ r.trans eq) id

theorem Limit.colength (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) (eq : finrank k (Head R) = finrank k D)
    (a : Invariant l P) (b : Invariant d P) (p : P ≠ ⊤)
    (z : ∀ r ∈ Ring.jacobson R, ∀ x, l r x ∈ P) :
    finrank k P + finrank k D = finrank k V := by
  obtain ⟨Q,e⟩ := P.exists_isCompl
  have nq : Q ≠ ⊥ := by
    intro v
    have m := e.sup_eq_top
    rw [v,sup_bot_eq] at m
    exact p m
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr nq
  have kill : Killed (quotAct a e.symm) := fun r j ↦ LinearMap.ext fun x ↦
    Submodule.projectionOnto_apply_of_mem_right e.symm (z r j x.val)
  have dim := (t.quot a b e.symm).line f h (quot_commute a b e.symm c) eq kill
  exact (congrArg (finrank k P + ·) dim.symm).trans (Submodule.finrank_add_eq_of_isCompl e)


omit [Module.Finite k D] in
theorem extend_radical (c : ∀ r s, Commute (l r) (d s))
    (a : Invariant l P) (b : Invariant d P) (p : P ≠ ⊤) :
    ∃ M : Submodule k V, P ≤ M ∧ M ≠ ⊤ ∧ Invariant l M ∧ Invariant d M ∧
      ∀ r ∈ Ring.jacobson R, ∀ x, l r x ∈ M := by
  obtain ⟨Q,h⟩ := P.exists_isCompl
  have nq : Q ≠ ⊥ := fun v ↦ p (by simpa only [v,sup_bot_eq] using h.sup_eq_top)
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr nq
  obtain ⟨N,t,i,j,u,_⟩ := radical_space (quot_commute a b h.symm c)
  let f := Q.projectionOnto P h.symm
  refine ⟨N.comap f,fun _ e ↦ Submodule.mem_comap.mpr
    ((Submodule.projectionOnto_apply_of_mem_right h.symm e).symm ▸ N.zero_mem),?_,?_,?_,?_⟩
  · intro m
    apply t
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y,rfl⟩ := Submodule.projectionOnto_surjective h.symm x
    exact (show y ∈ N.comap f from m.symm ▸ Submodule.mem_top)
  · exact fun r x e ↦ Submodule.mem_comap.mpr
      ((proj_left a h.symm r x).symm ▸ (show f (l r (f x).val) ∈ N from i r (f x) e))
  · exact fun s x e ↦ Submodule.mem_comap.mpr
      ((proj_left b h.symm s x).symm ▸ (show f (d s (f x).val) ∈ N from j s (f x) e))
  · exact fun r m x ↦ Submodule.mem_comap.mpr
      ((proj_left a h.symm r x).symm ▸ (show f (l r (f x).val) ∈ N from u r m (f x)))

theorem Limit.sup_ne (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) (eq : finrank k (Head R) = finrank k D)
    (a : Invariant l P) (b : Invariant d P) (p : P ≠ ⊤)
    (a' : Invariant l Q) (b' : Invariant d Q) (q : Q ≠ ⊤) : P ⊔ Q ≠ ⊤ := by
  obtain ⟨M,e,m,i,j,u⟩ := extend_radical c a b p
  obtain ⟨N,g,n,v,w,y⟩ := extend_radical c a' b' q
  have r : M ⊓ N ≠ ⊤ := fun z ↦ m (top_unique (z ▸ inf_le_left))
  have x := t.colength f h c eq i j m u
  have z := t.colength f h c eq
    (P := M ⊓ N) (fun s o k ↦ ⟨i s o k.1,v s o k.2⟩)
    (fun s o k ↦ ⟨j s o k.1,w s o k.2⟩) r (fun s l o ↦ ⟨u s l o,y s l o⟩)
  have same : M ⊓ N = M := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact fun top ↦ n (top_unique (top ▸ sup_le (e.trans (inf_eq_left.mp same)) g))

omit [Module.Finite k V] in
theorem Invariant.sup (p : Invariant l P) (q : Invariant l Q) : Invariant l (P ⊔ Q) :=
  fun r _ m ↦
    let ⟨x,u,y,v,e⟩ := Submodule.mem_sup.mp m
    e ▸ Submodule.mem_sup.mpr ⟨_,p r _ u,_,q r _ v,(map_add (l r) x y).symm⟩

theorem Limit.chain (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) (eq : finrank k (Head R) = finrank k D)
    (a : Invariant l P) (b : Invariant d P) (a' : Invariant l Q) (b' : Invariant d Q) :
    P ≤ Q ∨ Q ≤ P := by
  let M := P ⊔ Q
  have i := a.sup a'
  have j := b.sup b'
  by_contra! e
  have p : P.submoduleOf M ≠ ⊤ := fun u ↦ e.2 (le_sup_right.trans
    (Submodule.submoduleOf_eq_top.mp u))
  have q : Q.submoduleOf M ≠ ⊤ := fun u ↦ e.1 (le_sup_left.trans
    (Submodule.submoduleOf_eq_top.mp u))
  apply (t.sub i j).sup_ne f h (sub_commute i j c) eq
    (fun r x m ↦ a r x.val m) (fun s x m ↦ b s x.val m) p
    (fun r x m ↦ a' r x.val m) (fun s x m ↦ b' s x.val m) q
  exact (Submodule.submoduleOf_sup_of_le le_sup_left le_sup_right).symm.trans
    (Submodule.submoduleOf_self M)

end Subspace
end LiftingProblem.BT3.FinitePart
