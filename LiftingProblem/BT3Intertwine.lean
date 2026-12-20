module

public import LiftingProblem.BT3Pencil

/-! # From commuting with the action matrices to entrywise polynomial relations -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Module LinearMap Polynomial Marked

universe u
variable {k S U V H n J : Type u} [Field k] [Field S] [Algebra k S] [Fintype n]
  [DecidableEq n] [Fintype J] [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup H] [Module k H] [Module S H] [IsScalarTower k S H]

def Uniform (s : k[X]) (B : J → n → n → k[X]) (W : J → n → n → S)
    (Z P : n → n → Prop) (p : S[X]) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module S[X] N] (v : n × n → N),
    (∀ i j, Z i j → v (i,j) = 0) →
    (∀ r i j, (∑ l, (B r l j).map (algebraMap k S) • v (i,l)) =
      ∑ l, (Polynomial.C (W r i l) * s.map (algebraMap k S)) • v (l,j)) →
    ∀ i j, P i j → p • v (i,j) = 0

variable {s : k[X]} {B : J → n → n → k[X]} {W : J → n → n → S}
  {Z P : n → n → Prop} {p : S[X]}

omit [DecidableEq n] [Fintype J] in
theorem Uniform.entries (h : Uniform s B W Z P p)
    (T : Module.End k U) (F : n → n → U →ₗ[k] V) (e : V →ₗ[k] H)
    (hz : ∀ i j, Z i j → F i j = 0)
    (he : ∀ r i j u, (∑ l, e (F i l (aeval T (B r l j) u))) =
      ∑ l, W r i l • e (F l j (aeval T s u))) :
    ∀ i j, P i j → operator T p (e.comp (F i j)) = 0 :=
  let N := U →ₗ[k] H
  let θ : S[X] →ₐ[S] Module.End S N := aeval (lcomp S H T)
  letI : Module S[X] N := Module.compHom _ θ.toRingHom
  let v := fun j : n × n ↦ e.comp (F j.1 j.2)
  have eq : ∀ a : k[X], ∀ m : N, a.map (algebraMap k S) • m = m.comp (aeval T a) :=
    fun a m ↦ op_map T m a
  have sc : ∀ a : S, ∀ m : N, Polynomial.C a • m = a • m :=
    fun a m ↦ LinearMap.congr_fun (aeval_C (lcomp S H T) a) m
  h N v (fun i j hij ↦ by simp [v,hz i j hij])
    (fun r i j ↦ LinearMap.ext fun u ↦ by
      simp only [mul_smul,eq,sc,v]
      simp only [N,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
      exact he r i j u)

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The denominator can be common to all generators of the algebra. -/
def Clears (s : k[X]) (B : J → n → n → k[X]) (t : R) (M : J → Matrix n n R) : Prop :=
  ∀ r i j, aeval t (B r i j) = M r i j * aeval t s

def Intertwines (M : J → Matrix n n R) (ρ : R →ₐ[k] Module.End k U)
    (τ : R →ₐ[k] Module.End k V) (F : n → n → U →ₗ[k] V) : Prop :=
  ∀ r i j u, (∑ l, F i l (ρ (M r l j) u)) = ∑ l, τ (M r i l) (F l j u)

omit [DecidableEq n] [Fintype J] in
theorem Uniform.intertwine (h : Uniform s B W Z P p)
    {t : R} {M : J → Matrix n n R} (hc : Clears s B t M)
    {ρ : R →ₐ[k] Module.End k U} {τ : R →ₐ[k] Module.End k V}
    {F : n → n → U →ₗ[k] V} (hf : Intertwines M ρ τ F)
    (e : V →ₗ[k] H) (hz : ∀ i j, Z i j → F i j = 0)
    (out : ∀ r i l j u, e (τ (M r i l) (F l j u)) = W r i l • e (F l j u)) :
    ∀ i j, P i j → operator (ρ t) p (e.comp (F i j)) = 0 :=
  h.entries (ρ t) F e hz fun r i j u ↦
    have eq : ∀ l, aeval (ρ t) (B r l j) u = ρ (M r l j) (aeval (ρ t) s u) :=
      fun l ↦ by rw [aeval_algHom_apply,hc,map_mul,mul_apply_eq_comp,aeval_algHom_apply]
    calc
      _ = e (∑ l, F i l (ρ (M r l j) (aeval (ρ t) s u))) := by simp only [map_sum,eq]
      _ = _ := by rw [hf,map_sum]; exact Finset.sum_congr rfl fun l _ ↦ out _ _ _ _ _

omit [DecidableEq n] [Fintype J] in
theorem Respects.intertwines {M : J → Matrix n n R} {ρ : R →ₐ[k] Module.End k U}
    {F : Matrix n n (Module.End k U)} (h : Respects F ρ M) : Intertwines M ρ ρ F :=
  fun r i j u ↦ by
    simpa only [Matrix.mul_apply,Matrix.map_apply,LinearMap.sum_apply,mul_apply_eq_comp] using
      LinearMap.congr_fun (congrArg (fun N : Matrix n n (Module.End k U) ↦ N i j) (h r)) u

omit [DecidableEq n] [Fintype J] in
theorem Uniform.top {W : J → n → n → k} {p : k[X]} (lev : n → ℕ)
    (h : Uniform s B W (fun i _ ↦ lev i = 0) P p)
    {t : R} {M : J → Matrix n n R} (hc : Clears s B t M)
    (const : ∀ r i l, lev l ≠ 0 → M r i l = algebraMap k R (W r i l))
    {ρ : R →ₐ[k] Module.End k U} (sur : Function.Surjective (aeval (ρ t) p))
    {F : Matrix n n (Module.End k U)} (hf : Respects F ρ M) (hz : EmptyRows lev F) :
    ∀ i j, P i j → F i j = 0 :=
  have he := h.intertwine hc hf.intertwines LinearMap.id (fun i j hi ↦ hz i hi j)
    (fun r i l j _ ↦ (eq_or_ne (lev l) 0).elim
      (fun hl ↦ by simp [hz l hl j]) (fun hl ↦ by rw [const r i l hl,ρ.commutes]; rfl))
  fun i j hij ↦
    have zero := he i j hij
    have op := op_map (K := k) (ρ t) (F i j) p
    have eq : (F i j).comp (aeval (ρ t) p) = 0 :=
      op.symm.trans (by simpa only [Algebra.algebraMap_self,Polynomial.map_id,LinearMap.id_comp] using zero)
    LinearMap.ext fun v ↦ (sur v).elim fun u hu ↦ hu ▸ LinearMap.congr_fun eq u


section MarkedEntries
open TensorProduct
variable {K L ι : Type u} [Field K] [Algebra k K] [AddCommGroup L] [Module k L]
  {C : Chart k K (Fin 5)} {Q : Fin 5 → Submodule k L} {b : Basis ι k L}
  {f g : ι → k} {M : J → Matrix n n C.R}

omit [DecidableEq n] [Fintype J] in
theorem Uniform.marked {W : J → n → n → K} {p : K[X]}
    (h : Uniform s B W (fun _ _ ↦ False) P p)
    (hc : Clears s B (⟨C.t,C.ht⟩ : C.R) M)
    (hw : ∀ r i l, (M r i l).val = W r i l)
    {F : n → n → space C Q b f →ₗ[k] space C Q b g}
    (hf : Intertwines (k := k) (U := ↥(space C Q b f)) (V := ↥(space C Q b g)) M (action C Q b f) (action C Q b g) F) :
    ∀ i j, P i j → Killed p (F i j) := by
  have e := h.intertwine (U := ↥(space C Q b f)) (V := ↥(space C Q b g))
    (H := K ⊗[k] (L × L)) hc hf (space C Q b g).subtype (fun _ _ h ↦ h.elim)
    (fun r i l j u ↦ show (M r i l).val • (F l j u).val = W r i l • (F l j u).val from
      congrArg (· • (F l j u).val) (hw r i l))
  exact e

end MarkedEntries
end LiftingProblem.BT3.Block
