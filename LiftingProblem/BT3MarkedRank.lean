module

public import LiftingProblem.BT3Recurrence
public import LiftingProblem.BT3Triple
public import Mathlib.LinearAlgebra.FreeAlgebra

/-! # Infinite rank and scalar operators on the BT3 marked spaces -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked

open TensorProduct LinearMap Module Cardinal

universe u
variable {k K L B ι : Type u} {δ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup L] [Module k L] (C : Chart k K δ) (P : δ → Submodule k L)
  (b : Basis ι k L) (f : ι → k)

def constants : (L × L) →ₗ[k] space C P b f :=
  (TensorProduct.mk k K (L × L) 1).codRestrict _ (base_mem C P b f 1 C.R.one_mem)

theorem constants_injective : Function.Injective (constants C P b f) :=
  let ⟨η,hη⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  fun x y h ↦
    have eq : read η ((1 : K) ⊗ₜ[k] x) = read η ((1 : K) ⊗ₜ[k] y) :=
      congrArg (fun v : space C P b f ↦ read η v.val) h
    by simpa only [read_pure, hη, one_smul] using eq

theorem space_le (T : Subalgebra k K) (hr : C.R ≤ T) (hq : ∀ i, C.q i ∈ T) :
    space C P b f ≤ LinearMap.range (T.val.toLinearMap.rTensor (L × L)) :=
  let M := LinearMap.range (T.val.toLinearMap.rTensor (L × L))
  have pure : ∀ a ∈ T, ∀ x, a ⊗ₜ[k] x ∈ M :=
    fun a ha x ↦ ⟨(⟨a,ha⟩ : T) ⊗ₜ[k] x, rfl⟩
  Submodule.span_le.mpr fun _ hz ↦ hz.elim
    (fun ⟨_,ha,x,he⟩ ↦ he.symm ▸ pure _ (hr ha) x)
    (fun hx ↦ hx.elim
      (fun ⟨i,n,_,ha,x,_,he⟩ ↦ he.symm ▸ pure _
        (T.mul_mem (T.pow_mem (hq (some i)) n) (hr ha)) x)
      (fun ⟨n,_,ha,w,he⟩ ↦
        have hm := T.mul_mem (T.pow_mem (hq none) n) (hr ha)
        he.symm ▸ M.add_mem (pure _ hm (w,0)) (pure _ (T.mul_mem (hr C.ht) hm) (0,w))))

/-- The infinite dimension is exact, independently of the size of K over k. -/
theorem space_rank [Infinite ι] [Finite δ] (h : (C.D none).FG) :
    Module.rank k (space C P b f) = #ι :=
  let ⟨s,hs,he⟩ := Subalgebra.fg_def.mp h
  let S := s ∪ Set.range C.q
  let T := Algebra.adjoin k S
  have hr : C.R ≤ T := (C.base none).trans (he ▸ Algebra.adjoin_mono Set.subset_union_left)
  have hq : ∀ i, C.q i ∈ T := fun i ↦ Algebra.subset_adjoin (Set.mem_union_right s ⟨i,rfl⟩)
  have hi := aleph0_le_mk ι
  haveI : Finite S := hs.union (Set.finite_range _)
  have ht : Module.rank k T ≤ #ι := (Algebra.rank_adjoin_le S).trans
    (max_le (mk_lt_aleph0.le.trans hi) hi)
  le_antisymm
    ((Submodule.rank_mono (space_le C P b f T hr hq)).trans
      ((rank_range_le _).trans (rank_tensorProduct'.le.trans
        ((mul_le_mul' ht (doubled_rank b).le).trans (mul_eq_self hi).le))))
    ((doubled_rank b).ge.trans (LinearMap.rank_le_of_injective _ (constants_injective C P b f)))


/-- The R-action on U_f. -/
def action : C.R →ₐ[k] Module.End k (space C P b f) where
  toFun r :=
    { toFun := fun v ↦ ⟨r.val • v.val, stable C P b f _ r.property v.property⟩
      map_add' := fun v w ↦ Subtype.ext (smul_add r.val v.val w.val)
      map_smul' := fun a v ↦ Subtype.ext (smul_comm r.val a v.val) }
  map_zero' := LinearMap.ext fun v ↦ Subtype.ext (zero_smul K v.val)
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (one_smul K v.val)
  map_add' := fun r s ↦ LinearMap.ext fun v ↦ Subtype.ext (add_smul r.val s.val v.val)
  map_mul' := fun r s ↦ LinearMap.ext fun v ↦ Subtype.ext (mul_smul r.val s.val v.val)
  commutes' := fun a ↦ LinearMap.ext fun v ↦ Subtype.ext (IsScalarTower.algebraMap_smul K a v.val)

theorem action_faithful [Nonempty ι] : Function.Injective (action C P b f) :=
  let v := (b (Classical.arbitrary ι), (0 : L))
  have hv : v ≠ 0 := fun he ↦ b.ne_zero _ (congrArg Prod.fst he)
  have hn : (constants C P b f v).val ≠ 0 := fun he ↦ hv
    (constants_injective C P b f ((show constants C P b f v = 0 from Subtype.ext he).trans
      (map_zero _).symm))
  fun _ _ h ↦ Subtype.ext (smul_left_injective K hn
    (congrArg Subtype.val (LinearMap.congr_fun h (constants C P b f v))))

def shiftOp : Module.End k (space C P b f) := action C P b f ⟨C.t,C.ht⟩

theorem shift_pow (n : ℕ) (v : space C P b f) :
    ((shiftOp C P b f ^ n) v).val = (C.t ^ n) • v.val :=
  have eq : ∀ r : C.R, (action C P b f r v).val = r.val • v.val := fun _ ↦ rfl
  by rw [shiftOp, ← map_pow, eq, Subalgebra.coe_pow]

variable [CommRing B] [Algebra K B] [Algebra k B] [IsScalarTower k K B]
  {C P b f} {g : ι → k} {d : ℕ} (E : Curve C B (Fin (d+1)))

/-- The coefficients of y^(d+1) reduced in the power basis of K[y]/P. -/
def coeff : Fin (d+1) → K := E.basis.equivFun (E.σ C.t ^ (d+1))

def recurrence (m : space C P b f →ₗ[k] space C P b g) : Prop :=
  ∀ v, (m ((shiftOp C P b f ^ (d+1)) v)).val =
    ∑ i : Fin (d+1), coeff E i • (m ((shiftOp C P b f ^ i.val) v)).val

theorem relation_iff (m : space C P b f →ₗ[k] space C P b g) :
    relation E m ↔ recurrence E m :=
  have eq : ∀ n (v : space C P b f), (shiftOp C P b f ^ n) v =
      ⟨_, stable C P b f _ (C.R.pow_mem C.ht n) v.property⟩ :=
    fun n v ↦ Subtype.ext (shift_pow C P b f n v)
  by simp only [relation, recurrence, coeff, eq, Basis.constr_apply_fintype]


/-- The precise consequence of I5 once the polynomial relation is known.
No scalar or extension hypothesis on the maps is required. -/
theorem action_of_recurrence [Nonempty ι] (hp : PowerBasis E)
    (frac : Fractions k C.t) (hr : ScalarRigid P)
    (m : space C P b f →ₗ[k] space C P b g) (hm : recurrence E m) :
    (f ≠ g → m = 0) ∧ ∃ c : C.R, ∀ v, (m v).val = c.val • v.val :=
  let ⟨c,hc,hs,hn⟩ := rigidity E hp frac hr m ((relation_iff E m).mpr hm)
  ⟨fun h ↦ LinearMap.ext fun v ↦ Subtype.ext
    ((hs v).trans ((congrArg (fun a : K ↦ a • v.val) (hn h)).trans (zero_smul K v.val))),
    ⟨⟨c,hc⟩,hs⟩⟩

theorem end_of_recurrence [Nonempty ι] (hp : PowerBasis E)
    (frac : Fractions k C.t) (hr : ScalarRigid P)
    (m : Module.End k (space C P b f)) (hm : recurrence E m) :
    ∃! c : C.R, m = action C P b f c :=
  let ⟨c,hc⟩ := (action_of_recurrence E hp frac hr m hm).2
  have eq : m = action C P b f c := LinearMap.ext fun v ↦ Subtype.ext (hc v)
  ⟨c,eq,fun _ h ↦ action_faithful C P b f (h.symm.trans eq)⟩

/-- A single choice of five marks supplies all labels at once. -/
theorem marked_family {C : Chart k K (Fin 5)} (E : Curve C B (Fin (d+1))) (ι : Type u) [Infinite ι] (hp : PowerBasis E)
    (frac : Fractions k C.t) (h : (C.D none).FG) :
    ∃ Q : Fin 5 → Submodule k (ι →₀ k), ScalarRigid Q ∧
    ∀ (f : ι → k), Module.rank k (space C Q Finsupp.basisSingleOne f) = #ι ∧
      (∀ m : Module.End k (space C Q Finsupp.basisSingleOne f), recurrence E m →
        ∃! c : C.R, m = action C Q Finsupp.basisSingleOne f c) ∧
      ∀ g : ι → k, f ≠ g →
        ∀ m : space C Q Finsupp.basisSingleOne f →ₗ[k] space C Q Finsupp.basisSingleOne g,
          recurrence E m → m = 0 :=
  let ⟨Q,hr⟩ := Triple.five k ι
  ⟨Q,hr,fun f ↦ ⟨space_rank C Q Finsupp.basisSingleOne f h,
    end_of_recurrence E hp frac hr, fun _ hn m hm ↦
      (action_of_recurrence E hp frac hr m hm).1 hn⟩⟩

end LiftingProblem.BT3.Marked

