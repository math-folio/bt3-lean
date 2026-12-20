module
public import LiftingProblem.BT3Thin

/-! # B. Recovering the field embedding from a one-dimensional action -/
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

variable {L : Type u} [Ring L] [Algebra k L] {j : L →ₐ[k] Module.End k V}

def Through (j : L →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) :=
  ∃ i : L →ₐ[k] D, ∀ r, j r = d (i r)

variable [Module.Finite k V] [Module.Finite k D]

theorem cyclic (h : IsField D) (v : finrank k V = finrank k D) (d : D →ₐ[k] Module.End k V)
    {x : V} (n : x ≠ 0) : Bijective (d.toLinearMap.flip x) := by
  have inj : Injective (d.toLinearMap.flip x) := by
    apply ker_eq_bot.mp
    refine eq_bot_iff.mpr fun r m ↦ (Submodule.mem_bot k).mpr (Classical.byContradiction fun e ↦ ?_)
    obtain ⟨s,a⟩ := h.mul_inv_cancel e
    have b : d r x = 0 := mem_ker.mp m
    have t : d s (d r x) = x := by
      change (d s * d r) x = x
      rw [← map_mul,h.mul_comm,a,map_one]
      rfl
    exact n (t.symm.trans ((congrArg (d s) b).trans (map_zero _)))
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank v.symm).mp inj⟩

theorem through [Nontrivial V] (h : IsField D) (v : finrank k V = finrank k D)
    (c : ∀ r s, Commute (j r) (d s)) : Through j d := by
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  let e := LinearEquiv.ofBijective (d.toLinearMap.flip x) (cyclic h v d n)
  let i := e.symm.toLinearMap.comp (j.toLinearMap.flip x)
  have a (r) : d (i r) x = j r x := e.apply_symm_apply _
  have b (r) : j r = d (i r) := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨s,rfl⟩ := e.surjective y
    change (j r * d s) x = (d (i r) * d s) x
    rw [(c _ _).eq,← map_mul,h.mul_comm,map_mul]
    exact congrArg (d s) (a r).symm
  have o : i 1 = 1 := e.injective ((a _).trans ((DFunLike.congr_fun (map_one j) x).trans
    (DFunLike.congr_fun (map_one d) x).symm))
  have mul (r s) : i (r*s) = i r * i s := e.injective ((a _).trans (by
    change j (r*s) x = d (i r * i s) x
    rw [map_mul,b r,b s,map_mul]))
  exact ⟨AlgHom.ofLinearMap i o mul,b⟩

theorem inv_trivial (h : IsField D) (v : finrank k V = finrank k D) (a : Invariant d P) :
    P = ⊥ ∨ P = ⊤ := by
  by_cases z : P = ⊥
  · exact Or.inl z
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  exact Or.inr (top_unique fun y _ ↦
    let ⟨s,e⟩ := (cyclic h v d n).2 y
    e ▸ a s x m)

def headAct (z : Killed l) : Head R →ₐ[k] Module.End k V :=
  Ideal.Quotient.liftₐ _ l z

omit [Module.Finite k V] [Module.Finite k D] in
theorem head_commute (z : Killed l) (c : ∀ r s, Commute (l r) (d s)) (r : Head R) (s : D) :
    Commute (headAct z r) (d s) :=
  let ⟨y,a⟩ := Ideal.Quotient.mk_surjective r
  a ▸ c y s


variable [Module.Finite k R]

omit [Module.Finite k V] [Module.Finite k D] in
theorem agree [IsSepClosed k] (f : IsField (Head R)) (g : IsField D)
    (i j : Head R →ₐ[k] D) : i = j := by
  let _ := f.toField
  let _ := g.toField
  exact Subsingleton.elim i j

theorem top_embedding [Nontrivial V] (t : Limit l d) (f : IsField (Head R)) (h : IsField D)
    (c : ∀ r s, Commute (l r) (d s)) (eq : finrank k (Head R) = finrank k D) :
    ∃ (i : Head R ≃ₐ[k] D) (M : Submodule k V),
      Invariant l M ∧ Invariant d M ∧ finrank k M + finrank k D = finrank k V ∧
      ∀ r x, l r x - d (i (headMap k R r)) x ∈ M := by
  obtain ⟨M,p,a,b,z,_⟩ := radical_space c
  have dim := t.colength f h c eq a b p z
  obtain ⟨Q,e⟩ := M.exists_isCompl
  have nq : Q ≠ ⊥ := fun v ↦ p (by simpa only [v,sup_bot_eq] using e.sup_eq_top)
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr nq
  have kill : Killed (quotAct a e.symm) := fun r j ↦ LinearMap.ext fun x ↦
    Submodule.projectionOnto_apply_of_mem_right e.symm (z r j x.val)
  have rank := Nat.add_left_cancel ((Submodule.finrank_add_eq_of_isCompl e).trans dim.symm)
  obtain ⟨i,m⟩ := through h rank (head_commute kill (quot_commute a b e.symm c))
  let _ := f.toField
  have := h.nontrivial
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := i.toLinearMap) eq).mp i.injective
  refine ⟨AlgEquiv.ofBijective i ⟨i.injective,s⟩,M,a,b,dim,fun r x ↦ ?_⟩
  let π := Q.projectionOnto M e.symm
  have g : π (l r x) = π (d (i (headMap k R r)) x) := (proj_left a e.symm r x).trans
    ((DFunLike.congr_fun (m (headMap k R r)) (π x)).trans (proj_left b e.symm _ x).symm)
  let y := l r x - d (i (headMap k R r)) x
  have u : π y = 0 := (map_sub π _ _).trans (sub_eq_zero.mpr g)
  have v : Q.projection M e.symm y = 0 := congrArg Subtype.val u
  change y ∈ M
  simpa only [v,sub_zero] using Submodule.sub_projection_mem e.symm y

end Subspace
end LiftingProblem.BT3.FinitePart
