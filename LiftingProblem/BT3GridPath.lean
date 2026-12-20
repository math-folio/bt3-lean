module
public import LiftingProblem.BT3GridChart

/-! # B1. Composition without cancellation and the order of stages -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

namespace Direct
open Grid
variable {ι : Type} {M : ι → Obj k A}
  {H : ∀ i, Family W (M i)} {mems : ∀ i, M i ∈ C}
  {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
  {n : ι → ℕ} [IsSepClosed k] (w : ∀ i, Chart ra m (mems i) (H i) (n i))

omit [IsSepClosed k] in
theorem Grid.sparse {D : Type u} [Field D] [Algebra k D] {p n : ℕ}
    {S : Submodule k (Matrix (Fin p) (Fin n) D)} {i j} (h : Moves S) (a : Live S i j) :
    ∃ x ∈ S, x i j ≠ 0 ∧ ∀ r, r ≠ i → x r j = 0 := by
  by_cases e : Free S i j
  · exact ⟨_,e 1,by simp,fun r n ↦ by simp [Ne.symm n]⟩
  obtain ⟨x,m,u⟩ := a
  obtain ⟨y,l,c,b⟩ := clean m
  have t : y i j ≠ 0 := by rwa [b i j e]
  refine ⟨y,l,t,fun r n ↦ ?_⟩
  by_contra v
  exact n ((h.unique (c.bound l v) (c.bound l t)).mpr rfl)

def radicalBox (i j : ι) : Submodule k (Matrix (Fin (n j)) (Fin (n i)) (Residue U)) where
  carrier := {x | x ∈ (w i).space (w j) ∧ (i = j → ∀ (r : Fin (n j)) (s : Fin (n i)), r.val ≤ s.val → x r s = 0)}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ _ ↦ rfl⟩
  add_mem' := fun {x y} h g ↦ ⟨Submodule.add_mem _ h.1 g.1,
    fun e i j u ↦ by rw [Matrix.add_apply,h.2 e i j u,g.2 e i j u,add_zero]⟩
  smul_mem' := fun z x h ↦ ⟨Submodule.smul_mem _ z h.1,
    fun e i j u ↦ by rw [Matrix.smul_apply,h.2 e i j u,smul_zero]⟩

def precedes (x y : Σ i, Fin (n i)) :=
  let _ := (test_field m).toField
  Live (radicalBox w x.1 y.1) y.2 x.2

variable [Module.Finite k A] (d : Distinct B H)

include d in
theorem boxes [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U) (i j : ι) :
    let _ := (test_field m).toField
    Regular (radicalBox w i j) := by
  let _ := (test_field m).toField
  by_cases e : i = j
  · subst j
    have q : radicalBox w i i = (w i).strictSpace := by
      ext x
      exact ⟨fun h ↦ ⟨h.1,h.2 rfl⟩,fun h ↦ ⟨h.1,fun _ ↦ h.2⟩⟩
    rw [q]
    exact (w i).strict_regular ((w i).size tor nf (d.atom i))
  have q : radicalBox w i j = (w i).space (w j) := by
    ext x
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,fun z ↦ (e z).elim⟩⟩
  rw [q]
  exact (w i).regular (w j) tor nf (d.atom i) (d.atom j) (d.diff i j e)

include d in
theorem boxes_mul {i j l : ι} {x y} (a : x ∈ radicalBox w i j) (b : y ∈ radicalBox w j l) :
    y * x ∈ radicalBox w i l := by
  refine ⟨(w i).compose (w j) (w l) a.1 b.1,?_⟩
  rintro rfl
  by_cases e : i = j
  · subst j
    intro r s t
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rcases le_total r u with h|h
    · rw [b.2 rfl r u h,zero_mul]
    rw [a.2 rfl u s (le_trans h t),mul_zero]
  exact (w i).product_radical (w j) x a.1 y b.1 (d.atom i) (d.atom j) (d.diff i j e)

include d in
theorem stages [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U) :
    IsStrictOrder _ (precedes w) := by
  let _ := (test_field m).toField
  refine @IsStrictOrder.mk _ _ ?_ ?_
  · constructor
    rintro x ⟨y,h,t⟩
    exact t (h.2 rfl _ _ le_rfl)
  constructor
  rintro x y z a ⟨q,b,e⟩
  obtain ⟨r,h,u,o⟩ := Grid.sparse (boxes w d tor nf x.1 y.1).moves a
  refine ⟨_,boxes_mul w d h b,?_⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single y.2]
  · exact mul_ne_zero e u
  · intro i _ f
    rw [o _ f,mul_zero]
  simp

include d in
theorem same_chain [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U) (i : ι) (a b : Fin (n i)) :
    precedes w ⟨i,a⟩ ⟨i,b⟩ ↔ a < b := by
  let _ := (test_field m).toField
  constructor
  · rintro ⟨x,h,e⟩
    exact lt_of_not_ge fun t ↦ e (h.2 rfl _ _ t)
  intro h
  let j : Fin (n i) := ⟨a.val+1,by omega⟩
  have u : step (Residue U) (n i) ∈ radicalBox w i i := by
    refine ⟨(w i).shift_mem,fun _ r s e ↦ ?_⟩
    simp [step,show r.val ≠ s.val + 1 by omega]
  have v : step (Residue U) (n i) j a ≠ 0 := by simp [step,j]
  by_cases e : b = j
  · exact ⟨_,u,by change step (Residue U) (n i) b a ≠ 0; rw [e]; exact v⟩
  have l : j < b := by have : j.val = a.val + 1 := rfl; omega
  exact ((boxes w d tor nf i i).moves _ u _ _ v).1 b l |>.live

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
