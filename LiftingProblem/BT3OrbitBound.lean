module
public import LiftingProblem.BT3Deform

/-! # A1. Strict positivity of the extension dimension difference -/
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

def flag (k : Type u) [Field k] [Algebra k A] (I : Ideal A) (Z : Type u)
    [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z] :
    Submodule k (Module.End k Z) :=
  (shifts k I Z).comap (delta (act k A Z) (act k A Z))

variable {D H : A →ₗ[k] Module.End k Z} {F : Module.End k Z}

theorem preserves (h : Full I D) (s : delta D D F ∈ shifts k I Z)
    {z : Z} (hz : z ∈ lower I Z) : F z ∈ lower I Z := by
  obtain ⟨w,rfl⟩ := h.ge hz
  clear hz
  induction w using TensorProduct.inductionOn with
  | add _ _ x y => rw [map_add,map_add]; exact (lower I Z).add_mem x y
  | tmul a y =>
    have u : D a.val (F y) ∈ lower I Z :=
      h.le (show D a.val (F y) ∈ range (evaluated I D) from ⟨a ⊗ₜ[k] F y,rfl⟩)
    have v : F (D a.val y) - D a.val (F y) ∈ lower I Z := s.1 _ _
    exact (lower I Z).sub_mem_iff_left u |>.mp v

theorem in_flag (h : H ∈ shifts k I Z) (hd : Full I (act k A Z + H))
    (s : delta (act k A Z + H) (act k A Z + H) F ∈ shifts k I Z) : F ∈ flag k I Z := by
  have keep := fun z (hz : z ∈ lower I Z) ↦ preserves hd s hz
  refine ⟨fun a z ↦ ?_,fun a z hz ↦ ?_,fun a b z ↦ ?_⟩
  · have e := s.1 a z
    change F (a • z + H a z) - (a • F z + H a (F z)) ∈ lower I Z at e
    rw [map_add,add_sub_add_comm] at e
    exact ((lower I Z).add_mem_iff_left ((lower I Z).sub_mem (keep _ (h.1 a z)) (h.1 a _))).mp e
  · have e := s.2.1 a z hz
    change F (a • z + H a z) - (a • F z + H a (F z)) = 0 at e
    rw [h.2.1 a _ hz,h.2.1 a _ (keep _ hz),add_zero,add_zero] at e
    exact e
  · change F ((a*b) • z) - (a*b) • F z =
      a • (F (b • z) - b • F z) + (F (a • b • z) - a • F (b • z))
    rw [mul_smul,mul_smul,smul_sub]
    abel

omit [Module A Z] [IsScalarTower k A Z] in
theorem delta_id (D : A →ₗ[k] Module.End k Z) : delta D D LinearMap.id = 0 :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ sub_self _

theorem id_flag (I : Ideal A) : (LinearMap.id : Module.End k Z) ∈ flag k I Z := by
  rw [flag,Submodule.mem_comap,delta_id]
  exact Submodule.zero_mem _


variable [Module.Finite k Z]

theorem positive [Infinite k] [Module.Finite k A] [Nontrivial Z]
    (no : ¬ InfiniteLayer k A) (I : Ideal A) :
    finrank k (shifts k I Z) < finrank k (flag k I Z) := by
  obtain ⟨H,h,hd,r⟩ := generic_full (Z := Z) no I
  let D := act k A Z + H
  let L := (delta D D).comp (flag k I Z).subtype
  have le : shifts k I Z ≤ range L := by
    intro x hx
    obtain ⟨F,e⟩ := r hx
    exact ⟨⟨F,in_flag h hd (e.symm ▸ hx)⟩,e⟩
  have ne : ker L ≠ ⊥ := by
    intro e
    have m : (⟨LinearMap.id,id_flag I⟩ : flag k I Z) ∈ ker L := LinearMap.mem_ker.mpr (delta_id D)
    rw [e,Submodule.mem_bot] at m
    have eq : (LinearMap.id : Module.End k Z) = 0 := congrArg Subtype.val m
    obtain ⟨x,hx⟩ := exists_ne (0 : Z)
    exact hx (LinearMap.congr_fun eq x)
  exact (Submodule.finrank_mono le).trans_lt
    ((Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp ne))).trans_eq
      L.finrank_range_add_finrank_ker)

def Brick (A Z : Type u) [Ring A] [AddCommGroup Z] [Module A Z] : Prop :=
  Nontrivial Z ∧ ∀ f : Module.End A Z, f ≠ 0 → Function.Injective f

theorem brick_upper [Module.Finite k A] (I : Ideal A) (h : Brick A Z) :
    finrank k (flag k I Z) ≤ finrank k (shifts k I Z) + finrank k Z := by
  have : Nontrivial Z := h.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Z)
  let D := act k A Z
  let L := (delta D D).comp (flag k I Z).subtype
  have le : range L ≤ shifts k I Z := fun _ ⟨F,e⟩ ↦ e ▸ F.property
  let ev : ker L →ₗ[k] Z :=
    { toFun := fun f ↦ f.val.val x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective ev := by
    intro a b e
    let f := a - b
    have hf : ev f = 0 := (map_sub ev a b).trans (sub_eq_zero.mpr e)
    have comm (a : A) (z : Z) : f.val.val (a • z) = a • f.val.val z :=
      sub_eq_zero.mp (show f.val.val (a • z) - a • f.val.val z = 0 from
        LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp f.property) a) z)
    let g : Module.End A Z := { f.val.val.toAddMonoidHom with map_smul' := comm }
    have z : g = 0 := Classical.byContradiction fun ng ↦
      hx (h.2 g ng ((show g x = 0 from hf).trans (map_zero g).symm))
    exact sub_eq_zero.mp (Subtype.ext (Subtype.ext (LinearMap.ext
      fun y ↦ LinearMap.congr_fun z y)))
  exact L.finrank_range_add_finrank_ker.ge.trans
    (Nat.add_le_add (Submodule.finrank_mono le) (finrank_le_finrank_of_injective inj))

end LiftingProblem.BT3.FinitePart
