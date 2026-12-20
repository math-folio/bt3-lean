module
public import LiftingProblem.BT3Orbit

/-! # A1. The affine space of extensions with fixed ends -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
open Filter

variable {Z : Type u} [AddCommGroup Z] [Module k Z]
open TensorProduct
variable [Module A Z] [IsScalarTower k A Z] {I : Ideal A}

abbrev act (k A Z : Type u) [Field k] [Ring A] [Algebra k A] [AddCommGroup Z] [Module k Z]
    [Module A Z] [IsScalarTower k A Z] := (Algebra.lsmul k k Z (A := A)).toLinearMap

def shifts (k : Type u) [Field k] [Algebra k A] (I : Ideal A) (Z : Type u)
    [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z] :
    Submodule k (A →ₗ[k] Module.End k Z) where
  carrier := {H | (∀ a z, H a z ∈ lower I Z) ∧ (∀ a z, z ∈ lower I Z → H a z = 0) ∧
    ∀ a b z, H (a*b) z = a • H b z + H a (b • z)}
  zero_mem' := ⟨fun _ _ ↦ (lower I Z).zero_mem,fun _ _ _ ↦ rfl,
    fun a b z ↦ by simp only [LinearMap.zero_apply,smul_zero,add_zero]⟩
  add_mem' := fun {H G} h g ↦ ⟨fun a z ↦ (lower I Z).add_mem (h.1 a z) (g.1 a z),
    fun a z hz ↦ by simp only [LinearMap.add_apply,h.2.1 a z hz,g.2.1 a z hz,zero_add],
    fun a b z ↦ by
      simp only [LinearMap.add_apply,h.2.2,g.2.2,smul_add]
      abel⟩
  smul_mem' := fun c H h ↦ ⟨fun a z ↦ (lower I Z).smul_of_tower_mem c (h.1 a z),
    fun a z hz ↦ by simp only [LinearMap.smul_apply,h.2.1 a z hz,smul_zero],
    fun a b z ↦ by simp only [LinearMap.smul_apply,h.2.2,smul_add,smul_comm a c]⟩

variable {D H : A →ₗ[k] Module.End k Z}

theorem shifted_rep (h : H ∈ shifts k I Z) :
    ∃ f : A →ₐ[k] Module.End k Z, f.toLinearMap = act k A Z + H := by
  have z (x : Z) : H 1 x = 0 := by
    have e := h.2.2 1 1 x
    rw [one_mul,one_smul,one_smul] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  have one : (act k A Z + H) 1 = 1 :=
    LinearMap.ext fun x ↦ (congrArg₂ (· + ·) (one_smul A x) (z x)).trans (add_zero x)
  have mul (a b : A) : (act k A Z + H) (a*b) = (act k A Z + H) a * (act k A Z + H) b := by
    ext x
    change (a*b) • x + H (a*b) x = a • (b • x + H b x) + H a (b • x + H b x)
    rw [mul_smul,h.2.2,smul_add,map_add,h.2.1 a _ (h.1 b x),add_zero,add_assoc]
  exact ⟨AlgHom.ofLinearMap _ one mul,rfl⟩

def evaluated (I : Ideal A) (D : A →ₗ[k] Module.End k Z) : I ⊗[k] Z →ₗ[k] Z :=
  TensorProduct.lift (D.comp (I.restrictScalars k).subtype)

def Full (I : Ideal A) (D : A →ₗ[k] Module.End k Z) : Prop :=
  range (evaluated I D) = (lower I Z).restrictScalars k

theorem original_full (I : Ideal A) : Full I (act k A Z) := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul a z => exact lower_mem a.property z
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro z hz
    exact Submodule.smul_induction_on (p := fun x ↦ x ∈ range (evaluated I (act k A Z)))
      (show z ∈ lower I Z from hz)
      (fun a ha x _ ↦ ⟨(⟨a,ha⟩ : I) ⊗ₜ[k] x,rfl⟩)
      (fun _ _ ↦ Submodule.add_mem _)


omit [Module A Z] [IsScalarTower k A Z] in
theorem evaluated_line (I : Ideal A) (D H : A →ₗ[k] Module.End k Z) (t : k) :
    evaluated I (D + t • H) = evaluated I D + t • evaluated I H := by
  ext a z
  rfl

theorem full_line [Module.Finite k A] [Module.Finite k Z]
    (h : Full I D) (s : H ∈ shifts k I Z) :
    ∀ᶠ t : k in cofinite, Full I (D + t • H) := by
  have : Module.Finite k I := inferInstanceAs (Module.Finite k (I.restrictScalars k))
  have sub : range (evaluated I H) ≤ (lower I Z).restrictScalars k := by
    rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul a z => exact s.1 a.val z
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  filter_upwards [pencil_rank (evaluated I D) (evaluated I H)] with t le
  unfold Full at *
  rw [evaluated_line,← h]
  have sub' : range (evaluated I D + t • evaluated I H) ≤ range (evaluated I D) := by
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply]
    exact Submodule.add_mem _ (mem_range_self _ _) (Submodule.smul_mem _ t
      (h.ge (sub (mem_range_self _ _))))
  exact le_antisymm sub' (Classical.byContradiction fun ne ↦
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge sub' ne)).not_ge le)

theorem generic_full [Module.Finite k A] [Module.Finite k Z] [Infinite k]
    (no : ¬ InfiniteLayer k A) (I : Ideal A) :
    ∃ H ∈ shifts k I Z, Full I (act k A Z + H) ∧
      shifts k I Z ≤ range (delta (act k A Z + H) (act k A Z + H)) := by
  let P := {D | Full I D ∧ ∃ H ∈ shifts k I Z, D = act k A Z + H}
  have p : act k A Z ∈ P := ⟨original_full I,0,Submodule.zero_mem _,(add_zero _).symm⟩
  have family (D) (d : D ∈ P) (G) (g : G ∈ shifts k I Z) (t : k) :
      ∃ H ∈ shifts k I Z, D + t • G = act k A Z + H :=
    let ⟨_,H,h,e⟩ := d
    ⟨_,Submodule.add_mem _ h (Submodule.smul_mem _ t g),by rw [e,add_assoc]⟩
  obtain ⟨_,⟨hd,H,h,rfl⟩,r⟩ := open_orbit no P ⟨_,p⟩ (shifts k I Z)
    (fun D d G g t ↦
      let ⟨_,a,e⟩ := family D d G g t
      e.symm ▸ shifted_rep a)
    (fun D d G g ↦ (full_line d.1 g).mono fun t ht ↦ ⟨ht,family D d G g t⟩)
  exact ⟨H,h,hd,r⟩

end LiftingProblem.BT3.FinitePart
