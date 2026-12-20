module

public import LiftingProblem.BT3Intertwine

/-! # Applying a finite matrix representation to an arbitrary coefficient module -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Module LinearMap Cardinal

universe u
variable {k A R U V n J : Type u} [Field k] [Ring A] [Algebra k A] [CommRing R]
  [Algebra k R] [Fintype n] [DecidableEq n] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] (μ : A →ₐ[k] Matrix n n R)
  (ρ : R →ₐ[k] Module.End k U) (τ : R →ₐ[k] Module.End k V)

def onVectors : A →ₐ[k] Module.End k (n → U) :=
  (endVecAlgEquivMatrixEnd n k k U).symm.toAlgHom.comp (ρ.mapMatrix.comp μ)

@[instance_reducible] def moduleOn : Module A (n → U) :=
  Module.compHom _ (onVectors μ ρ).toRingHom

theorem tower :
    letI := moduleOn μ ρ
    IsScalarTower k A (n → U) :=
  letI := moduleOn μ ρ
  IsScalarTower.of_algebraMap_smul fun r x ↦ LinearMap.congr_fun ((onVectors μ ρ).commutes r) x

def entry (F : (n → U) →ₗ[k] (n → V)) (i j : n) : U →ₗ[k] V :=
  (LinearMap.proj i).comp (F.comp (LinearMap.single k (fun _ ↦ U) j))

theorem apply_entries (F : (n → U) →ₗ[k] (n → V)) (v : n → U) (i : n) :
    F v i = ∑ j, entry F i j (v j) :=
  have e : v = ∑ j, Pi.single j (v j) :=
    funext fun l ↦ by simp [Finset.sum_apply,Pi.single_apply]
  (congrArg (fun w ↦ F w i) e).trans
    ((congrFun (map_sum F _ _) i).trans (Finset.sum_apply _ _ _))

theorem on_single (a : A) (j : n) (u : U) (l : n) :
    onVectors μ ρ a (Pi.single j u) l = ρ (μ a l j) u :=
  show (∑ i, ρ (μ a l i) ((Pi.single j u : n → U) i)) = _ from by
    simp [Pi.single_apply, apply_ite]

theorem entries_intertwine (a : J → A) (F : (n → U) →ₗ[k] (n → V))
    (hf : ∀ r x, F (onVectors μ ρ r x) = onVectors μ τ r (F x)) :
    Intertwines (fun r ↦ μ (a r)) ρ τ (entry F) :=
  fun r i j u ↦
    calc
      _ = F (onVectors μ ρ (a r) (Pi.single j u)) i :=
        (by simpa only [on_single] using
          (apply_entries F (onVectors μ ρ (a r) (Pi.single j u)) i).symm)
      _ = _ := congrFun (hf (a r) (Pi.single j u)) i

theorem end_respects (a : J → A) (F : Module.End k (n → U))
    (hf : ∀ r x, F (onVectors μ ρ r x) = onVectors μ ρ r (F x)) :
    Respects (endVecAlgEquivMatrixEnd n k k U F) ρ (fun r ↦ μ (a r)) :=
  fun r ↦
    let e := endVecAlgEquivMatrixEnd n k k U
    let t := onVectors μ ρ (a r)
    have h : F * t = t * F := LinearMap.ext (hf (a r))
    have he : e t = (μ (a r)).map ρ := e.apply_symm_apply _
    show e F * (μ (a r)).map ρ = (μ (a r)).map ρ * e F from
      by rw [← he,← map_mul,← map_mul,h]

theorem indec [Nontrivial U] [Nonempty n] (a : J → A)
    (triv : ∀ F, Respects F ρ (fun r ↦ μ (a r)) → IsIdempotentElem F →
      F = 0 ∨ 1-F = 0) :
    letI := moduleOn μ ρ
    Indecomposable A (n → U) :=
  letI := moduleOn μ ρ
  letI := tower μ ρ
  ⟨inferInstance,fun P Q h ↦
    let E := P.projection Q h
    let F := E.restrictScalars k
    let e := endVecAlgEquivMatrixEnd n k k U
    have hf := end_respects μ ρ a F (fun r v ↦ E.map_smul r v)
    have hi : IsIdempotentElem F := show F*F = F from
      LinearMap.ext fun v ↦ LinearMap.congr_fun (Submodule.isIdempotentElem_projection h).eq v
    (triv _ hf (hi.map e)).imp
      (fun hz ↦
        have eq : F = 0 := e.injective (hz.trans (map_zero e).symm)
        (Submodule.range_projection h).symm.trans
          (LinearMap.range_eq_bot.mpr (LinearMap.ext fun x ↦ LinearMap.congr_fun eq x)))
      (fun hz ↦
        have eq : F = 1 := e.injective ((sub_eq_zero.mp hz).symm.trans (map_one e).symm)
        (Submodule.ker_projection h).symm.trans
          (LinearMap.ker_eq_bot.mpr (show Function.Injective F from eq.symm ▸
            (show Function.Injective (1 : Module.End k (n → U)) from Function.injective_id))))⟩

theorem separate [Nontrivial V] (a : J → A) (i : n)
    (zero : ∀ F, Intertwines (fun r ↦ μ (a r)) ρ τ F → ∀ j, F i j = 0) :
    letI := moduleOn μ ρ
    letI := moduleOn μ τ
    ¬ Nonempty ((n → U) ≃ₗ[A] (n → V)) :=
  letI := moduleOn μ ρ
  letI := moduleOn μ τ
  letI := tower μ ρ
  letI := tower μ τ
  fun ⟨e⟩ ↦
    let F := e.toLinearMap.restrictScalars k
    have h := zero _ (entries_intertwine μ ρ τ a F (fun r x ↦ e.map_smul r x))
    let ⟨w,hw⟩ := exists_ne (0 : V)
    let ⟨x,hx⟩ := e.surjective (fun _ ↦ w)
    hw ((congrFun hx i).symm.trans ((apply_entries F x i).trans
      (Finset.sum_eq_zero fun j _ ↦ LinearMap.congr_fun (h j) _)))

theorem maximum_from_actions {ι : Type u} [Infinite ι] [Module.Finite k A]
    (a : J → A) (i : n) (X : (ι → k) → Type u) [∀ f, AddCommGroup (X f)]
    [∀ f, Module k (X f)] [∀ f, Nontrivial (X f)] (D : ∀ f, R →ₐ[k] Module.End k (X f))
    (rank : ∀ f, Module.rank k (X f) = #ι)
    (triv : ∀ f F, Respects F (D f) (fun r ↦ μ (a r)) → IsIdempotentElem F →
      F = 0 ∨ 1-F = 0)
    (zero : ∀ f g, f ≠ g → ∀ F, Intertwines (fun r ↦ μ (a r)) (D f) (D g) F →
      ∀ j, F i j = 0) : Triple.Maximum k A ι :=
  haveI : Nonempty n := ⟨i⟩
  have hi := aleph0_le_mk ι
  have dim : ∀ f, Module.rank k (n → X f) = #ι :=
    fun f ↦ rank_fun_eq_lift_mul.trans (by
      simpa only [lift_uzero,lift_id,rank] using
        Cardinal.mul_eq_right hi (natCast_lt_aleph0.le.trans hi)
          (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := n))))
  ⟨⟨fun f ↦ n → X f,fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun f ↦ moduleOn μ (D f),fun f ↦ tower μ (D f),dim,
    fun f ↦ indec μ (D f) a (triv f),
    fun f g h ↦ separate μ (D f) (D g) a i (zero f g h)⟩,
    (power_def k ι).symm,fun _ Y _ _ _ _ hd hn ↦ count_upper Y hd hn⟩

end LiftingProblem.BT3.Block
