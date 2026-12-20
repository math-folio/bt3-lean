module

public import LiftingProblem.BT3Diagonal

/-! # Maximum BT3 count from two square-zero directions -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Double
open LinearMap Cardinal

universe u
variable {k L M ι : Type u} [Field k] [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M]

abbrev Sq (k : Type u) [Field k] := TrivSqZeroExt k (k × k)
abbrev Space (L : Type u) := L × L

def arrow (F : Module.End k L) : Module.End k (Space L) :=
  (LinearMap.inr k _ _).comp (F.comp (LinearMap.fst k _ _))

def arrows (D : Module.End k L) : (k × k) →ₗ[k] Module.End k (Space L) :=
  (LinearMap.fst k k k).smulRight (arrow LinearMap.id) +
  (LinearMap.snd k k k).smulRight (arrow D)

theorem arrows_apply (D : Module.End k L) (a : k × k) (x : Space L) :
    arrows D a x = (0, a.1 • x.1 + a.2 • D x.1) := by
  simp [arrows, arrow, Prod.smul_mk, Prod.mk_add_mk]

def action (D : Module.End k L) : Sq k →ₐ[k] Module.End k (Space L) :=
  TrivSqZeroExt.liftEquivOfComm ⟨arrows D, fun _ _ ↦ LinearMap.ext fun x ↦ by
    simp [arrows_apply]⟩

theorem generator (D : Module.End k L) (a : k × k) :
    action D (TrivSqZeroExt.inr a) = arrows D a := by
  simp [action, TrivSqZeroExt.liftEquivOfComm_apply]

theorem triangular {D : Module.End k L} {G : Module.End k M} (F : Space L →ₗ[k] Space M)
    (h : ∀ (a : Sq k) x, F (action D a x) = action G a (F x)) :
    ∃ T : L →ₗ[k] M, (∀ v, F (0,v) = (0,T v)) ∧ (∀ x, (F x).1 = T x.1) ∧
      ∀ v, T (D v) = G (T v) :=
  let T := (LinearMap.fst k M M).comp (F.comp (LinearMap.inl k _ _))
  have e : ∀ x : Space L, F (0, x.1) = (0, (F x).1) := fun x ↦ by
    simpa [generator, arrows_apply] using h (TrivSqZeroExt.inr (1,0)) x
  have bot : ∀ v, F (0, v) = (0, T v) := fun v ↦ e (v, 0)
  ⟨T, bot, fun x ↦ congrArg Prod.snd ((e x).symm.trans (bot _)), fun v ↦
    have eq : F (0, D v) = (0, G (F (v,0)).1) := by
      simpa [generator, arrows_apply] using h (TrivSqZeroExt.inr (0,1)) (v,0)
    congrArg Prod.snd ((bot _).symm.trans eq)⟩

variable {A : Type u} [Ring A] [Algebra k A]

@[instance_reducible] def act (q : A →ₐ[k] Sq k) (D : Module.End k L) : Module A (Space L) :=
  Module.compHom _ ((action D).comp q).toRingHom

theorem tower (q : A →ₐ[k] Sq k) (D : Module.End k L) :
    letI := act q D
    IsScalarTower k A (Space L) :=
  letI := act q D
  IsScalarTower.of_algebraMap_smul fun r x ↦
    LinearMap.congr_fun (((action D).comp q).commutes r) x

theorem indec [Nontrivial L] (q : A →ₐ[k] Sq k) (sur : Function.Surjective q)
    (D : Module.End k L)
    (rig : ∀ T : Module.End k L, (∀ v, T (D v) = D (T v)) → T = 0 ∨ Function.Injective T) :
    letI := act q D
    Indecomposable A (Space L) :=
  letI := act q D
  letI := tower q D
  ⟨inferInstance, fun U V h ↦
    let E := U.projection V h
    let ⟨T, bottom, top, comm⟩ := triangular (D := D) (G := D) (E.restrictScalars k)
      (fun a x ↦ (sur a).elim fun z hz ↦ hz ▸ E.map_smul z x)
    have btm : ∀ v, E (0,v) = (0,T v) := bottom
    have tp : ∀ x, (E x).1 = T x.1 := top
    (rig T comm).elim
      (fun hz ↦ Or.inl ((Submodule.eq_bot_iff U).mpr fun x hx ↦
        have fixed : E x = x := Submodule.projection_apply_left h ⟨x,hx⟩
        have h₁ : x.1 = 0 := ((congrArg Prod.fst fixed).symm.trans (tp x)).trans
          (LinearMap.congr_fun hz _)
        have he : E x = (0, T x.2) :=
          (congrArg E (show x = (0,x.2) from Prod.ext h₁ rfl)).trans (btm _)
        fixed.symm.trans (he.trans (Prod.ext rfl (LinearMap.congr_fun hz _)))))
      (fun hi ↦ Or.inr ((Submodule.eq_bot_iff V).mpr fun x hx ↦
        have vanish : E x = 0 := Submodule.projection_apply_right h ⟨x,hx⟩
        have h₁ : x.1 = 0 := hi (((tp x).symm.trans (congrArg Prod.fst vanish)).trans T.map_zero.symm)
        have he : E x = (0, T x.2) :=
          (congrArg E (show x = (0,x.2) from Prod.ext h₁ rfl)).trans (btm _)
        Prod.ext h₁ (hi ((congrArg Prod.snd (he.symm.trans vanish)).trans T.map_zero.symm))))⟩

theorem separate [Nontrivial L] (q : A →ₐ[k] Sq k) (sur : Function.Surjective q)
    (D : Module.End k L) (G : Module.End k M)
    (rig : ∀ T : L →ₗ[k] M, (∀ v, T (D v) = G (T v)) → T = 0) :
    letI := act q D
    letI := act q G
    ¬ Nonempty (Space L ≃ₗ[A] Space M) :=
  letI := act q D
  letI := act q G
  fun ⟨e⟩ ↦
    have sm : ∀ a x, e (action D a x) = action G a (e x) :=
      fun a x ↦ (sur a).elim fun z hz ↦ hz ▸ e.map_smul z x
    let F : Space L →ₗ[k] Space M := {
      toFun := e
      map_add' := e.map_add
      map_smul' := fun r x ↦
        (congrArg e (LinearMap.congr_fun ((action D).commutes r) x)).symm.trans
          ((sm _ x).trans (LinearMap.congr_fun ((action G).commutes r) (e x))) }
    let ⟨T, hc, _, comm⟩ := triangular F sm
    let ⟨w, hw⟩ := exists_ne (0 : L)
    have kill : e (0,w) = 0 := (hc w).trans (Prod.ext rfl (LinearMap.congr_fun (rig T comm) w))
    hw (congrArg Prod.snd (e.injective (kill.trans e.map_zero.symm)))

theorem maximum_of_family [Infinite ι] [Module.Finite k A] (q : A →ₐ[k] Sq k)
    (sur : Function.Surjective q) (X : (ι → k) → Type u) [∀ i, AddCommGroup (X i)]
    [∀ i, Module k (X i)] [∀ i, Nontrivial (X i)] (D : ∀ i, Module.End k (X i))
    (dim : ∀ i, Module.rank k (X i) = #ι)
    (rig : ∀ i j, ∀ T : X i →ₗ[k] X j, (∀ v, T (D i v) = D j (T v)) →
      T = 0 ∨ (i = j ∧ Function.Injective T)) : Triple.Maximum k A ι :=
  ⟨⟨fun i ↦ Space (X i), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun i ↦ act q (D i), fun i ↦ tower q (D i),
    fun i ↦ rank_prod.trans (by simpa only [lift_id, dim] using add_eq_self (aleph0_le_mk ι)),
    fun i ↦ indec q sur (D i) fun T h ↦ (rig i i T h).imp_right And.right,
    fun i j h ↦ separate q sur (D i) (D j) fun T ht ↦
      (rig i j T ht).resolve_right fun e ↦ h e.1⟩, (power_def k ι).symm,
    fun _ Y _ _ _ _ hd hn ↦ count_upper Y hd hn⟩

open Marked

theorem maximum_of_marks [Infinite ι] [Module.Finite k A] (q : A →ₐ[k] Sq k)
    (sur : Function.Surjective q) {P : Fin 5 → Submodule k L} (hp : ScalarRigid P)
    (b : Module.Basis ι k L) : Triple.Maximum k A ι :=
  let ⟨r⟩ := exists_primes k
  let X := fun f ↦ space r.chart P b f
  have dim : ∀ f, Module.rank k (X f) = #ι := fun f ↦ space_rank _ _ _ f (r.fg none)
  letI : ∀ f, Nontrivial (X f) := fun f ↦
    let z := (b (Classical.arbitrary ι), (0 : L))
    ⟨constants r.chart P b f z, constants r.chart P b f 0,
      fun e ↦ b.ne_zero _ (congrArg Prod.fst (constants_injective r.chart P b f e))⟩
  maximum_of_family q sur (fun f ↦ X f) (shiftOp r.chart P b) dim
    fun _ _ ↦ r.intertwiner hp

theorem maximum_of_quotient [Module.Finite k A] (q : A →ₐ[k] Sq k)
    (sur : Function.Surjective q) (ι : Type u) [Infinite ι] : Triple.Maximum k A ι :=
  let ⟨_, hp⟩ := Triple.five k ι
  maximum_of_marks q sur hp Finsupp.basisSingleOne

end LiftingProblem.BT3.Double
