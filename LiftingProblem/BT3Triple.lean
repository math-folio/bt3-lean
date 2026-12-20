module

public import LiftingProblem.BT3Marks
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # A sharp Brauer–Thrall count over a radical-square-zero quotient

The only literature input for arbitrary infinite rank is the diagonal field
case of Corner's five summands proposition. The field size is unrestricted.
-/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Triple
open LinearMap Cardinal

universe u
variable {k L ι : Type u} [Field k] [AddCommGroup L] [Module k L]

abbrev Block (L : Type u) := Fin 7 → L

def shift (k L : Type u) [Field k] [AddCommGroup L] [Module k L] :
    Module.End k (Block L) :=
  LinearMap.pi (Fin.cases 0 fun i ↦ LinearMap.proj i.castSucc)

def readout (D : Fin 6 → Module.End k L) : Module.End k (Block L) :=
  (LinearMap.single k (fun _ : Fin 7 ↦ L) 0).comp
    (LinearMap.proj 0 + ∑ i : Fin 6, (D i).comp (LinearMap.proj (R := k) (φ := fun _ : Fin 7 ↦ L) i.succ))

theorem shift_single (i : Fin 6) (x : L) :
    shift k L (Pi.single i.castSucc x) = Pi.single i.succ x :=
  funext (Fin.cases (by simp [shift]) fun j ↦ by simp [shift, Pi.single_apply])

theorem readout_zero (D : Fin 6 → Module.End k L) (x : L) :
    readout D (Pi.single 0 x) = Pi.single 0 x := by
  simp [readout]

theorem readout_succ (D : Fin 6 → Module.End k L) (i : Fin 6) (x : L) :
    readout D (Pi.single i.succ x) = Pi.single 0 (D i x) := by
  simp [readout, Pi.single_apply, apply_ite]

def corner (F : Module.End k (Block L)) : Module.End k L :=
  (LinearMap.proj 0).comp (F.comp (LinearMap.single k (fun _ ↦ L) 0))

theorem coordinates {D E : Fin 6 → Module.End k L} {F : Module.End k (Block L)}
    (s : ∀ v, F (shift k L v) = shift k L (F v))
    (r : ∀ v, F (readout D v) = readout E (F v)) (x : L) (i : Fin 7) :
    F (Pi.single i x) = Pi.single i (corner F x) :=
  Fin.induction (motive := fun j ↦ F (Pi.single j x) = Pi.single j (corner F x))
    (let y := F (Pi.single 0 x)
     have h : y = readout E y := (congrArg F (readout_zero D x)).symm.trans (r _)
     have eq : ∀ v, readout E v = Pi.single 0 (readout E v 0) :=
       fun v ↦ by simp [readout]
     h.trans ((eq y).trans (congrArg (fun v : Block L ↦ (Pi.single (0 : Fin 7) (v 0) : Block L)) h.symm)))
    (fun j ih ↦ (congrArg F (shift_single (k := k) j x)).symm.trans
      ((s _).trans ((congrArg (shift k L) ih).trans (shift_single j _)))) i

theorem commute {D E : Fin 6 → Module.End k L} {F : Module.End k (Block L)}
    (s : ∀ v, F (shift k L v) = shift k L (F v))
    (r : ∀ v, F (readout D v) = readout E (F v)) (i : Fin 6) (x : L) :
    corner F (D i x) = E i (corner F x) :=
  have eq := ((coordinates s r (D i x) 0).symm.trans
    ((congrArg F (readout_succ D i x)).symm.trans ((r _).trans
      ((congrArg (readout E) (coordinates s r x i.succ)).trans (readout_succ E i _)))))
  by simpa using congrFun eq 0

theorem retraction (P : Submodule k L) :
    ∃ u : Module.End k L, (∀ x, u x ∈ P) ∧ ∀ x ∈ P, u x = x :=
  let ⟨v, hv⟩ := (LinearMap.id : P →ₗ[k] P).exists_extend
  ⟨P.subtype.comp v, fun x ↦ (v x).property,
    fun x h ↦ congrArg P.subtype (LinearMap.congr_fun hv ⟨x,h⟩)⟩

def encode (P : Fin 5 → Submodule k L) (b : Module.Basis ι k L) (f : ι → k) :
    Fin 6 → Module.End k L :=
  Fin.cases (diagonal b f) fun i ↦ (retraction (P i)).choose

variable {P : Fin 5 → Submodule k L} {b : Module.Basis ι k L} {f g : ι → k}

/-- A map of the two operators must be scalar. A nonzero scalar recovers its label. -/
theorem rigid (hp : ScalarRigid P) {F : Module.End k (Block L)}
    (s : ∀ v, F (shift k L v) = shift k L (F v))
    (r : ∀ v, F (readout (encode P b f) v) = readout (encode P b g) (F v)) :
    ∃ c : k, (∀ v, F v = c • v) ∧ (c ≠ 0 → f = g) :=
  have h : Respects P P (corner F) := fun i x hx ↦
    let hu := (retraction (P i)).choose_spec
    have eq : corner F x = (retraction (P i)).choose (corner F x) :=
      (congrArg (corner F) (hu.2 x hx)).symm.trans (commute s r i.succ x)
    eq.symm ▸ hu.1 (corner F x)
  let ⟨c, hc⟩ := hp _ h
  have he : F = c • LinearMap.id :=
    LinearMap.pi_ext fun i x ↦ (coordinates s r x i).trans (by simp [hc, Pi.single_smul])
  ⟨c, fun v ↦ LinearMap.congr_fun he v,
    fun hn ↦ funext fun i ↦ smul_left_injective k (b.ne_zero i)
      ((diagonal_apply b f i).symm.trans ((smul_right_injective _ hn
        (calc
          c • diagonal b f (b i) = corner F (diagonal b f (b i)) := (hc _).symm
          _ = diagonal b g (corner F (b i)) := commute s r 0 (b i)
          _ = c • diagonal b g (b i) := (congrArg (diagonal b g) (hc _)).trans (map_smul _ _ _)
        )).trans (diagonal_apply b g i)))⟩

abbrev Sq (k : Type u) [Field k] := TrivSqZeroExt k (k × k × k)
abbrev Space (L : Type u) := Block L × Block L

def arrow (F : Module.End k (Block L)) : Module.End k (Space L) :=
  (LinearMap.inr k _ _).comp (F.comp (LinearMap.fst k _ _))

def arrows (D : Fin 6 → Module.End k L) : (k × k × k) →ₗ[k] Module.End k (Space L) :=
  (LinearMap.fst k k (k × k)).smulRight (arrow LinearMap.id) +
  ((LinearMap.fst k k k).comp (LinearMap.snd k k (k × k))).smulRight (arrow (shift k L)) +
  ((LinearMap.snd k k k).comp (LinearMap.snd k k (k × k))).smulRight (arrow (readout D))


theorem arrows_apply (D : Fin 6 → Module.End k L) (a : k × k × k) (x : Space L) :
    arrows D a x = (0, a.1 • x.1 + a.2.1 • shift k L x.1 + a.2.2 • readout D x.1) := by
  simp [arrows, arrow, Prod.smul_mk, Prod.mk_add_mk]

def action (D : Fin 6 → Module.End k L) : Sq k →ₐ[k] Module.End k (Space L) :=
  TrivSqZeroExt.liftEquivOfComm ⟨arrows D, fun _ _ ↦ LinearMap.ext fun x ↦ by
    simp [arrows_apply]⟩

theorem generator (D : Fin 6 → Module.End k L) (a : k × k × k) :
    action D (TrivSqZeroExt.inr a) = arrows D a := by
  simp [action, TrivSqZeroExt.liftEquivOfComm_apply]

/-- Every homomorphism is triangular with the same scalar on both diagonal blocks. -/
theorem triangular (hp : ScalarRigid P) (F : Module.End k (Space L))
    (h : ∀ (a : Sq k) x, F (action (encode P b f) a x) = action (encode P b g) a (F x)) :
    ∃ c : k, (∀ v, F (0, v) = (0, c • v)) ∧ (∀ x, (F x).1 = c • x.1) ∧ (c ≠ 0 → f = g) :=
  let T := (LinearMap.fst k (Block L) (Block L)).comp (F.comp (LinearMap.inl k _ _))
  have e : ∀ x : Space L, F (0, x.1) = (0, (F x).1) := fun x ↦ by
    simpa [generator, arrows_apply] using h (TrivSqZeroExt.inr (1,0,0)) x
  have bot : ∀ v, F (0, v) = (0, T v) := fun v ↦ e (v, 0)
  have s : ∀ v, T (shift k L v) = shift k L (T v) := fun v ↦
    have eq : F (0, shift k L v) = (0, shift k L (F (v,0)).1) := by
      simpa [generator, arrows_apply] using h (TrivSqZeroExt.inr (0,1,0)) (v,0)
    congrArg Prod.snd ((bot _).symm.trans eq)
  have r : ∀ v, T (readout (encode P b f) v) = readout (encode P b g) (T v) := fun v ↦
    have eq : F (0, readout (encode P b f) v) = (0, readout (encode P b g) (F (v,0)).1) := by
      simpa [generator, arrows_apply] using h (TrivSqZeroExt.inr (0,0,1)) (v,0)
    congrArg Prod.snd ((bot _).symm.trans eq)
  let ⟨c, hc, hl⟩ := rigid hp s r
  ⟨c, fun v ↦ (bot v).trans (congrArg (fun w ↦ ((0 : Block L),w)) (hc v)),
    fun x ↦ (congrArg Prod.snd ((e x).symm.trans (bot _))).trans (hc _), hl⟩

variable {A : Type u} [Ring A] [Algebra k A]

@[instance_reducible] def act (q : A →ₐ[k] Sq k) (D : Fin 6 → Module.End k L) : Module A (Space L) :=
  Module.compHom _ ((action D).comp q).toRingHom

theorem tower (q : A →ₐ[k] Sq k) (D : Fin 6 → Module.End k L) :
    letI := act q D
    IsScalarTower k A (Space L) :=
  letI := act q D
  IsScalarTower.of_algebraMap_smul fun r x ↦
    LinearMap.congr_fun (((action D).comp q).commutes r) x


theorem indec [Nontrivial L] (q : A →ₐ[k] Sq k) (sur : Function.Surjective q)
    (hp : ScalarRigid P) (b : Module.Basis ι k L) (f : ι → k) :
    letI := act q (encode P b f)
    Indecomposable A (Space L) :=
  let D := encode P b f
  letI := act q D
  letI := tower q D
  ⟨inferInstance, fun U V h ↦
    let E := U.projection V h
    let ⟨c, bottom, top, _⟩ := triangular (b := b) (f := f) (g := f) hp (E.restrictScalars k)
      (fun a x ↦ (sur a).elim fun z hz ↦ hz ▸ E.map_smul z x)
    have btm : ∀ v, E (0,v) = (0,c • v) := bottom
    have tp : ∀ x, (E x).1 = c • x.1 := top
    or_iff_not_imp_left.mpr fun hu ↦
      have hc : c ≠ 0 := fun hz ↦ hu ((Submodule.eq_bot_iff U).mpr fun x hx ↦
        have fixed : E x = x := Submodule.projection_apply_left h ⟨x,hx⟩
        have h₁ : x.1 = 0 := ((congrArg Prod.fst fixed).symm.trans (tp x)).trans
          (hz.symm ▸ zero_smul k x.1)
        have he : E x = (0, c • x.2) :=
          (congrArg E (show x = (0,x.2) from Prod.ext h₁ rfl)).trans (btm _)
        fixed.symm.trans (he.trans (Prod.ext rfl (hz.symm ▸ zero_smul k x.2))))
      (Submodule.eq_bot_iff V).mpr fun x hx ↦
        have vanish : E x = 0 := Submodule.projection_apply_right h ⟨x,hx⟩
        have h₁ : x.1 = 0 := (smul_eq_zero.mp
          ((tp x).symm.trans (congrArg Prod.fst vanish))).resolve_left hc
        have he : E x = (0, c • x.2) :=
          (congrArg E (show x = (0,x.2) from Prod.ext h₁ rfl)).trans (btm _)
        Prod.ext h₁ ((smul_eq_zero.mp (congrArg Prod.snd (he.symm.trans vanish))).resolve_left hc)⟩

theorem rank [Infinite ι] (b : Module.Basis ι k L) :
    Module.rank k (Space L) = #ι :=
  have hi := aleph0_le_mk ι
  have hb : Module.rank k (Block L) = #ι :=
    rank_fun_eq_lift_mul.trans (by
      simpa only [lift_uzero, ← b.mk_eq_rank''] using
        (Cardinal.mul_eq_right hi (natCast_lt_aleph0.le.trans hi)
          (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin 7)))))
  rank_prod.trans (by simpa only [lift_id, hb] using add_eq_self hi)


theorem separate [Nontrivial L] (q : A →ₐ[k] Sq k) (sur : Function.Surjective q)
    (hp : ScalarRigid P) (b : Module.Basis ι k L) :
    @PairwiseNoniso (ι → k) A _ (fun _ ↦ Space L) (fun _ ↦ inferInstance)
      (fun i ↦ act q (encode P b i)) :=
  fun i j h ⟨e⟩ ↦
    have sm : ∀ a x, e (action (encode P b i) a x) = action (encode P b j) a (e x) :=
      fun a x ↦ (sur a).elim fun z hz ↦ hz ▸ e.map_smul z x
    let F : Module.End k (Space L) := {
      toFun := e
      map_add' := e.map_add
      map_smul' := fun r x ↦
        (congrArg e (LinearMap.congr_fun ((action (encode P b i)).commutes r) x)).symm.trans
          ((sm _ x).trans (LinearMap.congr_fun ((action (encode P b j)).commutes r) (e x))) }
    let ⟨c, hc, _, same⟩ := triangular hp F sm
    have hz : c = 0 := Classical.byContradiction fun hn ↦ h (same hn)
    let ⟨w, hw⟩ := exists_ne (0 : Block L)
    have kill : e (0,w) = 0 := (hc w).trans (Prod.ext rfl (hz.symm ▸ zero_smul k w))
    hw (congrArg Prod.snd (e.injective (kill.trans e.map_zero.symm)))

/-- The lower and upper bounds use the same dimension and the same field. -/
def Maximum (k A ι : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  (∃ (X : (ι → k) → Type u) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module k (X i))
     (_ : ∀ i, Module A (X i)) (_ : ∀ i, IsScalarTower k A (X i)),
     (∀ i, Module.rank k (X i) = #ι) ∧ (∀ i, Indecomposable A (X i)) ∧ PairwiseNoniso A X) ∧
  #(ι → k) = #k ^ #ι ∧
  ∀ (β : Type u) (Y : β → Type u)
    [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)] [∀ j, Module A (Y j)]
    [∀ j, IsScalarTower k A (Y j)], (∀ j, Module.rank k (Y j) = #ι) →
    PairwiseNoniso A Y → #β ≤ #k ^ #ι

theorem maximum_of_marks [Infinite ι] [Module.Finite k A] (q : A →ₐ[k] Sq k)
    (sur : Function.Surjective q) (hp : ScalarRigid P) (b : Module.Basis ι k L) :
    Maximum k A ι :=
  letI : Nontrivial L := ⟨b (Classical.arbitrary ι), 0, b.ne_zero _⟩
  ⟨⟨fun _ ↦ Space L, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun i ↦ act q (encode P b i), fun i ↦ tower q (encode P b i),
    fun _ ↦ rank b, indec q sur hp b, separate q sur hp b⟩, (power_def k ι).symm,
    fun _ Y _ _ _ _ hd hn ↦ count_upper Y hd hn⟩

theorem finite_sq (k : Type u) [Field k] : Module.Finite k (Sq k) :=
  let e : (k × (k × k × k)) ≃ₗ[k] Sq k :=
    { toFun := fun x ↦ ⟨x.1,x.2⟩
      invFun := fun x ↦ (x.fst,x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Module.Finite.equiv e

/-- A. L. S. Corner, Fully rigid systems of modules, Rend. Sem. Mat. Univ.
Padova 82 (1989), p. 56, Proposition. Specialize to X = Y = ∅, R = H = k.
In the free basis, F ⊗ℤ k is the direct sum of copies of k. The five marks
are the images of the five tensored summands; id ⊗ φ acts on each copy by φ. -/
axiom Literature.corner_five (k ι : Type u) [Field k] [Infinite ι] :
  ∃ P : Fin 5 → Submodule k (ι →₀ k), ∀ θ : Module.End k (ι →₀ k), θ ≠ 0 →
    (∀ j x, x ∈ P j → θ x ∈ P j) →
    ∃ φ : Module.End k k, ∀ i a, θ (Finsupp.single i a) = Finsupp.single i (φ a)

theorem five (k ι : Type u) [Field k] [Infinite ι] :
    ∃ P : Fin 5 → Submodule k (ι →₀ k), ScalarRigid P :=
  letI := Classical.propDecidable
  let ⟨P, h⟩ := Literature.corner_five k ι
  ⟨P, fun θ ht ↦
    if hz : θ = 0 then ⟨0, fun x ↦ (LinearMap.congr_fun hz x).trans (zero_smul k x).symm⟩
    else
      let ⟨φ, he⟩ := h θ hz ht
      have eq : θ = (φ 1) • LinearMap.id := Finsupp.basisSingleOne.ext fun i ↦
        (he i 1).trans (by simp [Finsupp.smul_single])
      ⟨φ 1, fun x ↦ LinearMap.congr_fun eq x⟩⟩

/-- In every infinite rank, for any finite-dimensional algebra surjecting
onto the split square-zero algebra with three radical directions. -/
theorem maximum_of_quotient [Module.Finite k A] (q : A →ₐ[k] Sq k)
    (sur : Function.Surjective q) (ι : Type u) [Infinite ι] : Maximum k A ι :=
  let ⟨_, hp⟩ := five k ι
  maximum_of_marks q sur hp Finsupp.basisSingleOne

theorem maximum_sq (k ι : Type u) [Field k] [Infinite ι] : Maximum k (Sq k) ι :=
  letI := finite_sq k
  maximum_of_quotient (AlgHom.id k (Sq k)) Function.surjective_id ι

end LiftingProblem.BT3.Triple
