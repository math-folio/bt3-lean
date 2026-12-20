module
public import LiftingProblem.BT3Width

/-! # B1. Nonzero maps on adjacent layers -/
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
variable {T Z : Submodule k V} {i : Head R ≃ₐ[k] D}

theorem Step.rad (s : Step l d i P Q) (r : R) (m : r ∈ Ring.jacobson R) :
    ∀ x ∈ P, l r x ∈ Q := by
  intro x y
  have h := s.2.2.2 r x y
  have z : headMap k _ r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr m
  rwa [z,map_zero,map_zero,LinearMap.zero_apply,sub_zero] at h

variable [Module.Finite k D] [Module.Finite k V]

theorem Step.cover (s : Step l d i P Q) (a : Stable l d P) (h : IsField D)
    {x : V} (m : x ∈ P) (n : x ∉ Q) (y : V) (u : y ∈ P) :
    ∃ t : D, y - d t x ∈ Q := by
  have := h.nontrivial
  have p : 0 < finrank k D := finrank_pos
  obtain ⟨w,e,f⟩ := level_of_step a s p
  have v : x ∈ w.hi := e.symm ▸ m
  have j : y ∈ w.hi := e.symm ▸ u
  have dim : finrank k w.part = finrank k D := by
    have g := w.dim
    have h1 := congrArg (fun Z : Submodule k V ↦ finrank k Z) e
    have h2 := congrArg (fun Z : Submodule k V ↦ finrank k Z) f
    have z := s.2.2.1
    omega
  let π := w.part.projectionOnto w.base w.split
  let b : w.hi := ⟨x,v⟩
  let c : w.hi := ⟨y,j⟩
  have ker (b : w.hi) (r : π b = 0) : b.val ∈ Q := by
    have r' : w.part.projection w.base w.split b = 0 := congrArg Subtype.val r
    have q := Submodule.sub_projection_mem w.split b
    rw [r',sub_zero] at q
    exact f ▸ (show b.val ∈ w.lo from q)
  have nb : π b ≠ 0 := fun r ↦ n (ker b r)
  obtain ⟨t,g⟩ := (cyclic (D := D) (V := w.part) h dim (quotAct w.inv_d w.split) nb).2 (π c)
  have r : π (subAct w.top.2 t b) = π c := (proj_left w.inv_d w.split t b).trans g
  exact ⟨t,ker (c - subAct w.top.2 t b) ((map_sub π _ _).trans (sub_eq_zero.mpr r.symm))⟩

theorem Step.moves (s : Step l d i P Q) (u : Step l d i Q T)
    (a : Stable l d P) (t : Limit l d) (f : IsField (Head R)) (g : IsField D)
    (c : ∀ r y, Commute (l r) (d y)) (eq : finrank k (Head R) = finrank k D) :
    ∃ r ∈ Ring.jacobson R, ∃ x ∈ P, l r x ∉ T := by
  have := g.nontrivial
  have p : 0 < finrank k D := finrank_pos
  have m := s.2.2.1
  have n := u.2.2.1
  have v : T ≤ P := u.2.1.trans s.2.1
  have ne : T.submoduleOf P ≠ ⊤ := fun z ↦ by
    have y := Submodule.finrank_mono (Submodule.submoduleOf_eq_top.mp z)
    omega
  by_contra! bad
  have b := (t.sub a.1 a.2).colength f g (sub_commute a.1 a.2 c) eq
    (P := T.submoduleOf P) (fun r x h ↦ u.1.1 r x.val h) (fun r x h ↦ u.1.2 r x.val h)
    ne (fun r m x ↦ bad r m x.val x.property)
  rw [(Submodule.submoduleOfEquivOfLe v).finrank_eq] at b
  omega


def Moves (l : R →ₐ[k] Module.End k V) (r : R) (P T : Submodule k V) :=
  ∃ x ∈ P, l r x ∉ T

theorem Step.move_every (s : Step l d i P Q) (u : Step l d i Q T)
    (a : Stable l d P) (h : IsField D) (c : ∀ r y, Commute (l r) (d y))
    {r : R} (m : r ∈ Ring.jacobson R) (v : Moves l r P T)
    {x : V} (p : x ∈ P) (n : x ∉ Q) : l r x ∉ T := by
  intro z
  obtain ⟨y,b,e⟩ := v
  obtain ⟨w,g⟩ := s.cover a h p n y b
  have k := u.rad r m _ g
  rw [map_sub] at k
  have t : l r (d w x) ∈ T := (DFunLike.congr_fun (c r w).eq x).symm ▸ u.1.2 w _ z
  exact e ((sub_add_cancel (l r y) (l r (d w x))) ▸ T.add_mem k t)

omit [Module.Finite k D] [Module.Finite k V] in
theorem simultaneous {r s : R} (a : r ∈ Ring.jacobson R) (b : s ∈ Ring.jacobson R)
    (h : Moves l r P T) (u : Moves l s Q Z) :
    ∃ t ∈ Ring.jacobson R, Moves l t P T ∧ Moves l t Q Z := by
  by_cases y : Moves l s P T
  · exact ⟨s,b,y,u⟩
  by_cases x : Moves l r Q Z
  · exact ⟨r,a,h,x⟩
  obtain ⟨v,m,e⟩ := h
  obtain ⟨w,n,f⟩ := u
  have j : l s v ∈ T := Classical.byContradiction fun r ↦ y ⟨v,m,r⟩
  have k : l r w ∈ Z := Classical.byContradiction fun r ↦ x ⟨w,n,r⟩
  refine ⟨r+s,(Ring.jacobson R).add_mem a b,⟨v,m,?_⟩,w,n,?_⟩
  · rw [map_add,LinearMap.add_apply]
    exact fun p ↦ e ((T.add_mem_iff_left j).mp p)
  · rw [map_add,LinearMap.add_apply]
    exact fun p ↦ f ((Z.add_mem_iff_right k).mp p)

end Subspace
end LiftingProblem.BT3.FinitePart
