module
public import LiftingProblem.BT3SeenMaps

/-! # B. Finite sums with varying summands -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

variable {C W : Set (Obj k A)} {U : Obj k A}
def Obj.direct {ι : Type} [Fintype ι] (M : ι → Obj k A) : Obj k A where
  V := ∀ i, (M i).V

theorem Torsion.fin_direct (t : Torsion C) {n : ℕ} (M : Fin n → Obj k A) (h : ∀ i, M i ∈ C) :
    Obj.direct M ∈ C := by
  induction n with
  | zero => exact t.zero _ (inferInstanceAs (Subsingleton (∀ i, (M i).V)))
  | succ n ih =>
    exact t.iso (t.sum (h 0) (ih (fun i ↦ M i.succ) (fun i ↦ h i.succ)))
      (Fin.consLinearEquiv A (fun i ↦ (M i).V))

theorem Torsion.direct (t : Torsion C) {ι : Type} [Fintype ι] (M : ι → Obj k A)
    (h : ∀ i, M i ∈ C) : Obj.direct M ∈ C :=
  let e := (Fintype.equivFin ι).symm
  t.iso (t.fin_direct (M ∘ e) (fun i ↦ h (e i))) (LinearEquiv.piCongrLeft A (fun i ↦ (M i).V) e)

namespace Extension
namespace Direct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Obj k A}
    (B : Set (Obj k A)) (H : ∀ i, Family W (M i))

omit [DecidableEq ι] in
def out (M : ι → Obj k A) (i : ι) : (Obj.direct M).V →ₗ[A] (M i).V :=
  LinearMap.proj (φ := fun j ↦ (M j).V) i

def into (M : ι → Obj k A) (i : ι) : (M i).V →ₗ[A] (Obj.direct M).V :=
  LinearMap.single A (fun j ↦ (M j).V) i

def family : Family W (Obj.direct M) where
  spaces T := ⨅ i, ((H i).spaces T).comap (pushMap (X := Obj.direct M) (Y := M i) T (out M i))
  lower T h _ v := (Submodule.mem_iInf _).mpr fun i ↦ (H i).lower _ h
    (preserves_of_map (W := Set.univ) (i := LinearMap.id) (j := LinearMap.id) (u := out M i)
      (X := Obj.direct M) (Z := Obj.direct M) (Y := M i) (V := M i) (out M i) rfl T trivial _ v)
  pull a b p _ v := (Submodule.mem_iInf _).mpr fun i ↦
    (H i).pull a b p _ ((Submodule.mem_iInf _).mp v i)

omit [DecidableEq ι] in
theorem seen_out (i : ι) : Seen B (family H) (H i) (out M i) :=
  fun _ _ _ a ↦ (Submodule.mem_iInf _).mp a i

theorem seen_into (i : ι) : Seen B (H i) (family H) (into M i) := by
  intro T _ c h
  refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
  change Obj.push T (Obj.direct M) (M j) (out M j)
    (Obj.push T (M i) (Obj.direct M) (into M i) c) ∈ (H j).spaces T
  by_cases e : j = i
  · subst j
    rw [show Obj.push T (Obj.direct M) (M i) (out M i)
        (Obj.push T (M i) (Obj.direct M) (into M i) c) = c
      from Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Pi.single_eq_same _ _)]
    exact h
  · rw [show Obj.push T (Obj.direct M) (M j) (out M j)
        (Obj.push T (M i) (Obj.direct M) (into M i) c) = 0
      from Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Pi.single_eq_of_ne e _)]
    exact (H j).spaces T |>.zero_mem

def entry (f : corner B (family H)) (i j : ι) : morphisms B (H j) (H i) :=
  ⟨_,(seen_out B H i).comp ((show Seen B (family H) (family H) f.val from f.property).comp
    (seen_into B H j))⟩

theorem entries (f : corner B (family H)) (x : (Obj.direct M).V) (i : ι) :
    out M i (f.val x) = ∑ j, (entry B H f i j).val (out M j x) :=
  have e : x = ∑ j, into M j (out M j x) :=
    funext fun l ↦ by
      change x l = (∑ j, Pi.single (M := fun i ↦ (M i).V) j (x j)) l
      rw [Finset.sum_apply,Finset.sum_eq_single l]
      · exact (Pi.single_eq_same (M := fun i ↦ (M i).V) l (x l)).symm
      · exact fun j _ n ↦ Pi.single_eq_of_ne (Ne.symm n) _
      · simp
  (congrArg (fun w ↦ out M i (f.val w)) e).trans
    ((congrArg (out M i) (map_sum f.val _ _)).trans (map_sum _ _ _))


theorem entry_mul (f g : corner B (family H)) (i j : ι) :
    (entry B H (f*g) i j).val =
      ∑ z, (entry B H f i z).val.comp (entry B H g z j).val :=
  LinearMap.ext fun x ↦ (entries B H f (g.val (into M j x)) i).trans
    (LinearMap.sum_apply Finset.univ (fun z ↦ (entry B H f i z).val.comp (entry B H g z j).val) x).symm

def join (U : Obj k A) (x : ∀ i, Fiber B (H i) U) : Fiber B (family H) U :=
  ∑ i, fiberMap (seen_into B H i) U (x i)

theorem project_join (x : ∀ i, Fiber B (H i) U) (i : ι) :
    fiberMap (seen_out B H i) U (join B H U x) = x i := by
  unfold join
  rw [map_sum,Finset.sum_eq_single i]
  · obtain ⟨w,h⟩ := (floorSpace B (H i) U).mkQ_surjective (x i)
    rw [← h]
    exact congrArg (floorSpace B (H i) U).mkQ (Subtype.ext (Subtype.ext
      (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Pi.single_eq_same _ _)))
  · intro j _ h
    obtain ⟨w,e⟩ := (floorSpace B (H j) U).mkQ_surjective (x j)
    rw [← e]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change Obj.push U (Obj.direct M) (M i) (out M i)
      (Obj.push U (M j) (Obj.direct M) (into M j) w.val) ∈ forced B (H i) U
    rw [show Obj.push U (Obj.direct M) (M i) (out M i)
      (Obj.push U (M j) (Obj.direct M) (into M j) w.val) = 0 from
        Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Pi.single_eq_of_ne (Ne.symm h) _)]
    exact (forced B (H i) U).zero_mem
  · simp

theorem project_left (r : corner B (family H)) (x : ∀ i, Fiber B (H i) U) (i : ι) :
    fiberMap (seen_out B H i) U (cornerAction B (family H) U r (join B H U x)) =
      ∑ j, onFiber B (H j) (H i) U (entry B H r i j) (x j) := by
  unfold join
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨w,e⟩ := (floorSpace B (H j) U).mkQ_surjective (x j)
  rw [← e]
  rfl

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
