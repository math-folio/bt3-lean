module

public import LiftingProblem.BT3Annihilator
public import Mathlib.Algebra.Module.Injective

/-! # Lifting the scalar rows without lifting the other entries integrally

The generic field is an injective module over every coefficient subring.
Extending the inclusion along the faithful action, for the action by
precomposition, gives a single functional treating all top rows at once.
-/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3
open Module LinearMap

universe u
variable {R K k U : Type u} [CommRing R] [Field K] [Field k]
  [AddCommGroup U] [Module k U]

theorem field_baer [Algebra R K] (h : Function.Injective (algebraMap R K)) :
    Module.Baer R K :=
  fun I g ↦
    letI := Classical.propDecidable
    if hn : ∃ x : I, x.val ≠ 0 then
      let ⟨x,hx⟩ := hn
      let φ := algebraMap R K
      have nz : φ x.val ≠ 0 := (map_ne_zero_iff _ h).mpr hx
      let a := g x / φ x.val
      ⟨(Algebra.linearMap R K).smulRight a, fun y hy ↦
        have eq : y • x = x.val • (⟨y,hy⟩ : I) := Subtype.ext (mul_comm _ _)
        have e : φ y * g x = φ x.val * g ⟨y,hy⟩ :=
          (Algebra.smul_def y _).symm.trans (((map_smul g y x).symm.trans
            ((congrArg g eq).trans (map_smul g _ _))).trans (Algebra.smul_def _ _))
        show φ y * (g x / φ x.val) = g ⟨y,hy⟩ from by
          rw [← mul_div_assoc,e,mul_comm,mul_div_cancel_right₀ _ nz]⟩
    else
      ⟨0,fun y hy ↦ (map_zero g).symm.trans (congrArg g
        (Subtype.ext (Classical.byContradiction fun he ↦ hn ⟨⟨y,hy⟩,Ne.symm he⟩)))⟩

variable [Algebra k R]

def preAction (ρ : R →ₐ[k] Module.End k U) : R →+* Module.End k (Module.End k U) where
  toFun r := LinearMap.lcomp k U (ρ r)
  map_zero' := LinearMap.ext fun f ↦ by rw [map_zero]; exact f.comp_zero
  map_one' := LinearMap.ext fun f ↦ by rw [map_one]; rfl
  map_add' r s := LinearMap.ext fun f ↦ by rw [map_add]; exact LinearMap.comp_add (ρ r) (ρ s) f
  map_mul' r s := LinearMap.ext fun f ↦ by rw [mul_comm,map_mul]; rfl

theorem scalar_lift [Algebra R K] (inc : Function.Injective (algebraMap R K))
    (ρ : R →ₐ[k] Module.End k U) (faith : Function.Injective ρ) :
    ∃ ψ : Module.End k U →+ K, (∀ r, ψ (ρ r) = algebraMap R K r) ∧
      ∀ (v : Module.End k U) r, ψ (v * ρ r) = ψ v * algebraMap R K r :=
  letI : Module R (Module.End k U) := Module.compHom _ (preAction ρ)
  let i : R →ₗ[R] Module.End k U :=
    { toFun := ρ
      map_add' := map_add ρ
      map_smul' := fun r s ↦ (congrArg ρ (mul_comm r s)).trans (map_mul ρ _ _) }
  let ⟨ψ,hψ⟩ := (field_baer inc).extension_property i faith (Algebra.linearMap R K)
  ⟨ψ.toAddMonoidHom,LinearMap.congr_fun hψ,fun v r ↦ (map_smul ψ r v).trans
    ((Algebra.smul_def _ _).trans (mul_comm _ _))⟩

namespace Block
open Matrix

variable {n J : Type u} [Fintype n] [DecidableEq n]
  (lev : n → ℕ) (M : J → Matrix n n R)

def Respects (F : Matrix n n (Module.End k U)) (ρ : R →ₐ[k] Module.End k U)
    (M : J → Matrix n n R) : Prop := ∀ a, F * (M a).map ρ = (M a).map ρ * F

def EmptyRows {S : Type u} [Zero S] (F : Matrix n n S) : Prop :=
  ∀ i, lev i = 0 → ∀ j, F i j = 0

def OnRows [Algebra R K] (ρ : R →ₐ[k] Module.End k U) (F : Matrix n n (Module.End k U))
    (L : Matrix n n K) : Prop :=
  ∀ i, lev i = 0 → ∀ j, ∃ r : R, F i j = ρ r ∧ L i j = algebraMap R K r

def FixedColumns : Prop :=
  ∀ a i j, lev j ≠ 0 → ∃ c : k, M a i j = algebraMap k R c

variable [Algebra R K]

omit [DecidableEq n] in
theorem lift_rows (inc : Function.Injective (algebraMap R K))
    (ρ : R →ₐ[k] Module.End k U) (faith : Function.Injective ρ)
    (fixed : FixedColumns (k := k) lev M)
    (F : Matrix n n (Module.End k U)) (hf : Respects F ρ M)
    (h : ∀ i, lev i = 0 → ∀ j, ∃ r, F i j = ρ r) :
    ∃ L : Matrix n n K, OnRows lev ρ F L ∧
      ∀ a, L * (M a).map (algebraMap R K) = (M a).map (algebraMap R K) * L :=
  let ⟨ψ,hs,hr⟩ := scalar_lift inc ρ faith
  let φ := algebraMap R K
  have left : ∀ a i j l, ψ (ρ (M a i l) * F l j) = φ (M a i l) * ψ (F l j) :=
    fun a i j l ↦
      (eq_or_ne (lev l) 0).elim (fun hl ↦
        let ⟨r,he⟩ := h l hl j
        by rw [he,← map_mul,hs,map_mul,hs])
        (fun hl ↦
          let ⟨c,hc⟩ := fixed a i l hl
          have eq := Algebra.commutes c (F l j)
          by rw [hc,ρ.commutes,eq,← ρ.commutes,hr,mul_comm])
  ⟨F.map ψ,fun i hi j ↦
    let ⟨r,e⟩ := h i hi j
    ⟨r,e,(congrArg ψ e).trans (hs r)⟩,
    fun a ↦ Matrix.ext fun i j ↦
      have e := congrArg ψ (congrArg (fun N : Matrix n n (Module.End k U) ↦ N i j) (hf a))
      by simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,hr,left] using e⟩

variable {lev} {ρ : R →ₐ[k] Module.End k U} {F : Matrix n n (Module.End k U)}
  {L : Matrix n n K}

omit [DecidableEq n] in
theorem OnRows.square (inc : Function.Injective (algebraMap R K))
    (e : OnRows lev ρ F L) (tri : ∀ i, lev i = 0 → ∀ j, lev j ≠ 0 → L i j = 0)
    (G : Matrix n n K) (H : Matrix n n (Module.End k U)) (he : OnRows lev ρ H G) :
    OnRows lev ρ (F * H) (L * G) :=
  let φ := algebraMap R K
  fun i hi j ↦
    have ex : ∀ l, ∃ r : R, F i l * H l j = ρ r ∧ L i l * G l j = φ r := fun l ↦
      let ⟨r,hf,hl⟩ := e i hi l
      (eq_or_ne (lev l) 0).elim (fun h ↦
        let ⟨s,hh,hg⟩ := he l h j
        ⟨r*s,by rw [hf,hh,map_mul],by rw [hl,hg,map_mul]⟩)
        (fun h ↦
          have hz : r = 0 := inc ((hl.symm.trans (tri i hi l h)).trans (map_zero φ).symm)
          ⟨0,by rw [hf,hz,map_zero,zero_mul],by rw [tri i hi l h,zero_mul,map_zero]⟩)
    ⟨∑ l, (ex l).choose,
      Matrix.mul_apply.trans ((Finset.sum_congr rfl fun l _ ↦ (ex l).choose_spec.1).trans
        (map_sum ρ _ _).symm),
      Matrix.mul_apply.trans ((Finset.sum_congr rfl fun l _ ↦ (ex l).choose_spec.2).trans
        (map_sum φ _ _).symm)⟩

omit [Fintype n] in
theorem OnRows.one_sub (e : OnRows lev ρ F L) : OnRows lev ρ (1-F) (1-L) :=
  fun i hi j ↦
    let ⟨r,hf,hl⟩ := e i hi j
    ⟨(if i = j then 1 else 0) - r,
      by simp only [Matrix.sub_apply,Matrix.one_apply,map_sub,apply_ite,map_one,map_zero,hf],
      by simp only [Matrix.sub_apply,Matrix.one_apply,map_sub,apply_ite,map_one,map_zero,hl]⟩

omit [DecidableEq n] [Fintype n] in
theorem OnRows.zero (inc : Function.Injective (algebraMap R K))
    (e : OnRows lev ρ F L) (h : EmptyRows lev L) : EmptyRows lev F :=
  fun i hi j ↦
    let ⟨r,hr,he⟩ := e i hi j
    have eq : r = 0 := inc (he.symm.trans ((h i hi j).trans (map_zero _).symm))
    hr.trans ((congrArg ρ eq).trans (map_zero _))

theorem OnRows.unit (inc : Function.Injective (algebraMap R K))
    (faith : Function.Injective ρ) (e : OnRows lev ρ F L)
    (tri : ∀ i, lev i = 0 → ∀ j, lev j ≠ 0 → L i j = 0)
    (idem : IsIdempotentElem F) (hu : IsUnit L) : EmptyRows lev (1-F) :=
  have sq : OnRows lev ρ F (L*L) := idem.eq ▸ e.square inc tri L F e
  have hh : EmptyRows lev ((1-L)*L) := fun i hi j ↦
    let ⟨r,hr,he⟩ := e i hi j
    let ⟨s,hs,hm⟩ := sq i hi j
    by rw [sub_mul,one_mul,Matrix.sub_apply,he,hm,faith (hr.symm.trans hs),sub_self]
  let ⟨B,hB⟩ := hu.exists_right_inv
  have hz : EmptyRows lev (1-L) := fun i hi j ↦
    have eq : (1-L)*L*B = 1-L := by rw [mul_assoc,hB,mul_one]
    by rw [← eq,Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by rw [hh i hi l,zero_mul]
  e.one_sub.zero inc hz

omit [DecidableEq n] in
theorem kill_top (idem : IsIdempotentElem F) (e : EmptyRows lev F)
    (down : ∀ i j, lev i ≠ 0 → lev j ≠ 0 → lev i ≤ lev j → F i j = 0) : F = 0 :=
  have all : ∀ m : ℕ, ∀ i, lev i ≤ m → ∀ j, F i j = 0 :=
    Nat.rec (fun i hi ↦ e i (Nat.eq_zero_of_le_zero hi))
      (fun m ih i hi j ↦ (eq_or_ne (lev i) 0).elim (fun h ↦ e i h j)
        (fun h ↦
          calc
            _ = (F*F) i j := congrArg (fun N : Matrix _ _ _ ↦ N i j) idem.eq.symm
            _ = 0 := Matrix.mul_apply.trans (Finset.sum_eq_zero fun l _ ↦
              (le_or_gt (lev l) m).elim (fun hl ↦ by rw [ih l hl j,mul_zero])
                (fun hl ↦ by rw [down i l h (by omega) (by omega),zero_mul]))))
  Matrix.ext fun i j ↦ all _ i le_rfl j

def LocalRows (lev : n → ℕ) (M : J → Matrix n n K) : Prop :=
  ∀ L : Matrix n n K, (∀ a, L * M a = M a * L) →
    (∀ i, lev i = 0 → ∀ j, lev j ≠ 0 → L i j = 0) ∧
      (¬ IsUnit L → EmptyRows lev L)

theorem trivial_projection (inc : Function.Injective (algebraMap R K))
    (faith : Function.Injective ρ) (fixed : FixedColumns (k := k) lev M)
    (generic : LocalRows lev (fun a ↦ (M a).map (algebraMap R K)))
    (down : ∀ G, Respects G ρ M → EmptyRows lev G →
      ∀ i j, lev i ≠ 0 → lev j ≠ 0 → lev i ≤ lev j → G i j = 0)
    (hf : Respects F ρ M) (idem : IsIdempotentElem F)
    (sc : ∀ i, lev i = 0 → ∀ j, ∃ r, F i j = ρ r) :
    F = 0 ∨ 1 - F = 0 :=
  let ⟨L,hL,comm⟩ := lift_rows lev M inc ρ faith fixed F hf sc
  let ⟨tri,rad⟩ := generic L comm
  (em (IsUnit L)).symm.imp (fun hn ↦
    have h := hL.zero inc (rad hn)
    kill_top idem h (down F hf h)) (fun hu ↦
    have h := hL.unit inc faith tri idem hu
    have hg : Respects (1-F) ρ M := fun a ↦ by rw [sub_mul,mul_sub,one_mul,mul_one,hf a]
    kill_top idem.one_sub h (down _ hg h))

end Block
end LiftingProblem.BT3
