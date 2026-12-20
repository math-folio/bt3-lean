module
public import LiftingProblem.BT3Weight

/-! # B. Subquotients between consecutive stable subspaces -/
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

structure Level (l : R →ₐ[k] Module.End k V) (d : D →ₐ[k] Module.End k V) where
  hi : Submodule k V
  lo : Submodule k V
  lt : lo < hi
  top : Stable l d hi
  bottom : Stable l d lo
  rad : ∀ r ∈ Ring.jacobson R, ∀ x ∈ hi, l r x ∈ lo

theorem level_of_step (a : Stable l d P) {i : Head R ≃ₐ[k] D} (h : Step l d i P Q)
    (p : 0 < finrank k D) : ∃ s : Level l d, s.hi = P ∧ s.lo = Q := by
  obtain ⟨b,u,v,w⟩ := h
  have n : Q ≠ P := by intro e; rw [e] at v; omega
  refine ⟨⟨P,Q,lt_of_le_of_ne u n,a,b,?_⟩,rfl,rfl⟩
  intro r m x y
  have g := w r x y
  have z : headMap k _ r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr m
  rwa [z,map_zero,map_zero,LinearMap.zero_apply,sub_zero] at g

def level_of_killed (z : Killed l) (d : D →ₐ[k] Module.End k V) [Nontrivial V] : Level l d :=
  ⟨⊤,⊥,bot_lt_top,⟨fun _ _ _ ↦ Submodule.mem_top,fun _ _ _ ↦ Submodule.mem_top⟩,
    ⟨fun r x h ↦ (Submodule.mem_bot k).mpr (by rw [(Submodule.mem_bot k).mp h,map_zero]),
     fun s x h ↦ (Submodule.mem_bot k).mpr (by rw [(Submodule.mem_bot k).mp h,map_zero])⟩,
    fun r m x _ ↦ (Submodule.mem_bot k).mpr (DFunLike.congr_fun (z r m) x)⟩

namespace Level
variable (s : Level l d)

abbrev base := s.lo.submoduleOf s.hi

def part : Submodule k s.hi := Classical.choose s.base.exists_isCompl

theorem split : IsCompl s.part s.base := (Classical.choose_spec s.base.exists_isCompl).symm

theorem nontrivial : Nontrivial s.part := by
  apply Submodule.nontrivial_iff_ne_bot.mpr
  intro e
  have m := s.split.sup_eq_top
  rw [e,bot_sup_eq] at m
  exact s.lt.not_ge (Submodule.submoduleOf_eq_top.mp m)

theorem dim [Module.Finite k V] :
    finrank k s.part + finrank k s.lo = finrank k s.hi := by
  have e := (Submodule.submoduleOfEquivOfLe s.lt.le).finrank_eq
  exact (congrArg (finrank k s.part + ·) e.symm).trans (Submodule.finrank_add_eq_of_isCompl s.split)

theorem inv_l : Invariant (subAct s.top.1) s.base := fun r x m ↦ s.bottom.1 r x.val m
theorem inv_d : Invariant (subAct s.top.2) s.base := fun r x m ↦ s.bottom.2 r x.val m

theorem killed : Killed (quotAct s.inv_l s.split) :=
  fun r m ↦ LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_of_mem_right s.split
    (show subAct s.top.1 r x.val ∈ s.base from s.rad r m _ x.val.property)

def inc : s.part →ₗ[k] V := s.hi.subtype.comp s.part.subtype

def proj : V →ₗ[k] s.part :=
  (s.part.projectionOnto s.base s.split).comp (s.hi.projectionOnto _
    (Classical.choose_spec s.hi.exists_isCompl))

theorem proj_zero {x : V} (m : x ∈ s.lo) : s.proj x = 0 := by
  unfold proj
  rw [LinearMap.comp_apply,Submodule.projectionOnto_apply_of_mem_left _ (s.lt.le m)]
  exact Submodule.projectionOnto_apply_of_mem_right s.split m

theorem proj_left (r : R) (x : s.part) :
    s.proj (l r (s.inc x)) = headAct s.killed (headMap k _ r) x := by
  exact congrArg (s.part.projectionOnto s.base s.split)
    (Submodule.projectionOnto_apply_of_mem_left (Classical.choose_spec s.hi.exists_isCompl)
      (s.top.1 r _ x.val.property))

theorem proj_right (r : D) (x : s.part) :
    s.proj (d r (s.inc x)) = quotAct s.inv_d s.split r x := by
  exact congrArg (s.part.projectionOnto s.base s.split)
    (Submodule.projectionOnto_apply_of_mem_left (Classical.choose_spec s.hi.exists_isCompl)
      (s.top.2 r _ x.val.property))

end Level
end Subspace
end LiftingProblem.BT3.FinitePart
