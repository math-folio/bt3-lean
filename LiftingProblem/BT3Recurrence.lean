module

public import LiftingProblem.BT3MarkedModule

/-! # From one mixed polynomial relation to scalar rigidity on the actual U_f

The single relation is the monic relation for y in B, evaluated by
precomposition on the source and by scalar multiplication on the target.
No extension of a map to a rational function field is assumed. -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked
open TensorProduct LinearMap Module

universe u
variable {k K H L B ι : Type u} {δ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup H] [Module k H] [AddCommGroup L] [Module k L]
  [CommRing B] [Algebra K B] [Algebra k B] [IsScalarTower k K B]
  {C : Chart k K δ} {P : δ → Submodule k L} {b : Basis ι k L} {f g : ι → k}
  {d : ℕ} (E : Curve C B (Fin (d+1)))

/-- K is generated as a field by the parameter. -/
def Fractions (k : Type u) [Field k] [Algebra k K] (t : K) : Prop :=
  ∀ a : K, ∃ s ∈ Algebra.adjoin k ({t} : Set K), s ≠ 0 ∧ s*a ∈ Algebra.adjoin k ({t} : Set K)

def PowerBasis : Prop := ∀ i, E.basis i = E.σ C.t ^ (i : Fin (d+1)).val

def sample (u : Module.End k (K ⊗[k] H)) :
    K ⊗[k] H →ₗ[k] B →ₗ[K] K ⊗[k] H where
  toFun v := E.basis.constr k fun i ↦ u ((C.t ^ i.val) • v)
  map_add' v w := E.basis.ext fun i ↦ by simp only [LinearMap.add_apply, Basis.constr_basis, smul_add, map_add]
  map_smul' c v := E.basis.ext fun i ↦ by
    simp only [Basis.constr_basis, RingHom.id_apply, LinearMap.smul_apply, smul_comm _ c, map_smul]

variable {u : Module.End k (K ⊗[k] (L × L))}

def Recurs (U : Submodule k (K ⊗[k] (L × L))) (u : Module.End k (K ⊗[k] (L × L))) : Prop :=
  ∀ v ∈ U, u ((C.t ^ (d+1)) • v) = sample E u v (E.σ C.t ^ (d+1))

theorem sample_at (hp : PowerBasis E) (v : K ⊗[k] (L × L)) (i : Fin (d+1)) :
    sample E u v (E.σ C.t ^ i.val) = u ((C.t ^ i.val) • v) :=
  (hp i) ▸ E.basis.constr_basis k (fun j ↦ u ((C.t ^ j.val) • v)) i

theorem sample_one (hp : PowerBasis E) (v : K ⊗[k] (L × L)) :
    sample E u v 1 = u v := by
  simpa using sample_at E (u := u) hp v 0


theorem shift (hp : PowerBasis E) (h : Recurs E (space C P b f) u)
    {v} (hv : v ∈ space C P b f) (z : B) :
    sample E u (C.t • v) z = sample E u v (E.σ C.t * z) :=
  have hn : ∀ n ≤ d+1, sample E u v (E.σ C.t ^ n) = u ((C.t ^ n) • v) :=
    fun n hle ↦ if he : n = d+1 then he.symm ▸ (h v hv).symm
      else sample_at E hp v ⟨n, lt_of_le_of_ne hle he⟩
  have eq : sample E u (C.t • v) = (sample E u v).comp (LinearMap.mulLeft K (E.σ C.t)) :=
    E.basis.ext fun i ↦ by
      rw [hp i, sample_at E hp, comp_apply, mulLeft_apply, ← pow_succ', hn _ i.isLt, pow_succ,
        mul_smul]
  LinearMap.congr_fun eq z

theorem polynomial_shift (hp : PowerBasis E) (h : Recurs E (space C P b f) u)
    {a : K} (ha : a ∈ Algebra.adjoin k ({C.t} : Set K))
    {v} (hv : v ∈ space C P b f) (z : B) :
    sample E u (a • v) z = sample E u v (E.σ a * z) :=
  have sub : Algebra.adjoin k ({C.t} : Set K) ≤ C.R :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr C.ht)
  have all : ∀ w ∈ space C P b f, ∀ r : B, sample E u (a • w) r = sample E u w (E.σ a * r) :=
    Algebra.adjoin_induction
      (p := fun s _ ↦ ∀ w ∈ space C P b f, ∀ r : B, sample E u (s • w) r = sample E u w (E.σ s * r))
      (fun _ ht w hw r ↦ (Set.mem_singleton_iff.mp ht).symm ▸ shift E hp h hw r)
      (fun c w _ r ↦ by
        rw [E.σ.commutes, ← Algebra.smul_def, IsScalarTower.algebraMap_smul, map_smul,
          LinearMap.smul_apply, map_smul_of_tower])
      (fun s t _ _ hs ht w hw r ↦ by
        rw [add_smul, map_add, LinearMap.add_apply, hs w hw, ht w hw, map_add, add_mul, map_add])
      (fun s t _ ht hs ht' w hw r ↦ by
        rw [mul_smul, hs _ (stable C P b f _ (sub ht) hw), ht' _ hw, map_mul E.σ, mul_comm (E.σ s) (E.σ t),
          mul_assoc]) ha
  all _ hv z

theorem fraction_shift (hp : PowerBasis E) (h : Recurs E (space C P b f) u)
    (frac : Fractions k C.t) {a : K} {v} (hv : v ∈ space C P b f)
    (hav : a • v ∈ space C P b f) (z : B) :
    sample E u (a • v) z = sample E u v (E.σ a * z) :=
  let ⟨s,hs,hn,hsa⟩ := frac a
  have eq : E.σ s * (E.σ s⁻¹ * z) = z := by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]
  have eq' : E.σ (s*a) * (E.σ s⁻¹ * z) = E.σ a * z := by
    rw [mul_comm s a, map_mul, mul_assoc, eq]
  by
    simpa only [eq, eq'] using
      (polynomial_shift E hp h hs hav (E.σ s⁻¹ * z)).symm.trans
        ((congrArg (fun x ↦ sample E u x (E.σ s⁻¹ * z)) (mul_smul s a v).symm).trans
          (polynomial_shift E hp h hsa hv _))


def recover (u : Module.End k (K ⊗[k] H)) : Family k K B H :=
  ((sample E u).comp (TensorProduct.mk k K H 1)).flip

theorem recover_pure (hp : PowerBasis E) (h : Recurs E (space C P b f) u)
    (frac : Fractions k C.t) (a : K) (x : L × L) (hx : a ⊗ₜ[k] x ∈ space C P b f) :
    u (a ⊗ₜ[k] x) = applyFamily E (recover E u) (a ⊗ₜ[k] x) :=
  have hm : a • ((1 : K) ⊗ₜ[k] x) ∈ space C P b f := by simpa only [smul_tmul', smul_eq_mul, mul_one]
    using hx
  show u (a ⊗ₜ[k] x) = sample E u (1 ⊗ₜ[k] x) (E.σ a) from by
    simpa only [sample_one E hp, smul_tmul', smul_eq_mul, mul_one] using
      fraction_shift E hp h frac (base_mem C P b f 1 C.R.one_mem x) hm 1

theorem recover_graph (hp : PowerBasis E) (h : Recurs E (space C P b f) u)
    (frac : Fractions k C.t) (a : K) (w : L)
    (hx : graphVec (k := k) C.t a w ∈ space C P b f) :
    u (graphVec (k := k) C.t a w) = applyFamily E (recover E u) (graphVec (k := k) C.t a w) :=
  let v := graphVec (k := k) C.t 1 w
  have hv : v ∈ space C P b f := (space C P b f).add_mem
    (base_mem C P b f 1 C.R.one_mem _) (base_mem C P b f _ (C.R.mul_mem C.ht C.R.one_mem) _)
  have mul : a • v = graphVec (k := k) C.t a w := by
    simp only [v, graphVec, smul_add, smul_tmul', smul_eq_mul, mul_one, mul_comm a C.t]
  have step : u (graphVec (k := k) C.t a w) = sample E u v (E.σ a) := by
    simpa only [sample_one E hp, mul, mul_one] using
      fraction_shift E hp h frac hv (show a • v ∈ space C P b f from mul.symm ▸ hx) 1
  have eq : sample E u v (E.σ a) = sample E u (1 ⊗ₜ[k] (w,0)) (E.σ a) +
      sample E u (1 ⊗ₜ[k] (0,w)) (E.σ (C.t * a)) := by
    simpa only [v, graphVec, map_add, LinearMap.add_apply, mul_one, smul_tmul', smul_eq_mul,
      map_mul E.σ] using congrArg (sample E u (1 ⊗ₜ[k] (w,0)) (E.σ a) + ·)
        (shift E hp h (base_mem C P b f 1 C.R.one_mem (0,w)) (E.σ a))
  step.trans (eq.trans (map_add (applyFamily E (recover E u)) (a ⊗ₜ[k] (w,0)) ((C.t*a) ⊗ₜ[k] (0,w))).symm)

/-- Extend the map using its actual values on powers of the constant vectors.
No compatibility assumption on the extension outside U is needed. -/
theorem recover_on_space (hp : PowerBasis E) (h : Recurs E (space C P b f) u)
    (frac : Fractions k C.t) :
    Set.EqOn u (applyFamily E (recover E u)) (space C P b f : Set _) :=
  LinearMap.eqOn_span (s := generators C P b f) fun _ hz ↦ hz.elim
    (fun ⟨a,ha,x,e⟩ ↦ e.symm ▸ recover_pure E hp h frac a x (base_mem C P b f a ha x))
    (fun h' ↦ h'.elim
      (fun ⟨i,n,a,ha,x,hx,e⟩ ↦ e.symm ▸ recover_pure E hp h frac _ x (mark_mem C P b f i n a ha x hx))
      (fun ⟨n,a,ha,w,e⟩ ↦ e.symm ▸ recover_graph E hp h frac _ w (graph_mem C P b f n a ha w)))


/-- The monic relation on an actual map U_f → U_g. Every argument of the map
is in U_f, and sums on the right take place in the ambient K-vector space. -/
def relation (m : space C P b f →ₗ[k] space C P b g) : Prop :=
  ∀ v : space C P b f,
    (m ⟨(C.t ^ (d+1)) • v.val, stable C P b f _ (C.R.pow_mem C.ht _) v.property⟩).val =
      E.basis.constr k (fun i ↦
        (m ⟨(C.t ^ i.val) • v.val, stable C P b f _ (C.R.pow_mem C.ht _) v.property⟩).val)
          (E.σ C.t ^ (d+1))

theorem rigidity [Nonempty ι] (hp : PowerBasis E) (frac : Fractions k C.t)
    (hr : ScalarRigid P) (m : space C P b f →ₗ[k] space C P b g) (hm : relation E m) :
    ∃ c ∈ C.R, (∀ v, (m v).val = c • v.val) ∧ (f ≠ g → c = 0) :=
  ((space C P b g).subtype.comp m).exists_extend.elim fun u hu ↦
    have onU : ∀ v : space C P b f, u v.val = (m v).val := fun v ↦ LinearMap.congr_fun hu v
    have step : Recurs E (space C P b f) u := fun v hv ↦
      have eq : (fun i : Fin (d+1) ↦ u ((C.t ^ i.val) • v)) =
          fun i ↦ (m ⟨_, stable C P b f _ (C.R.pow_mem C.ht i.val) hv⟩).val :=
        funext fun i ↦ onU ⟨_, stable C P b f _ (C.R.pow_mem C.ht i.val) hv⟩
      (onU ⟨_, stable C P b f _ (C.R.pow_mem C.ht (d+1)) hv⟩).trans
        ((hm ⟨v,hv⟩).trans (congrArg (fun a ↦ E.basis.constr k a (E.σ C.t ^ (d+1))) eq.symm))
    have agree : ∀ v : space C P b f, (m v).val = applyFamily E (recover E u) v.val :=
      fun v ↦ (onU v).symm.trans (recover_on_space E hp step frac v.property)
    have maps : ∀ z ∈ space C P b f, applyFamily E (recover E u) z ∈ space C P b g :=
      fun z hz ↦ (agree ⟨z,hz⟩) ▸ (m ⟨z,hz⟩).property
    let ⟨c,hc,hs,hn⟩ := scalar E hr maps
    ⟨c,hc,fun v ↦ (agree v).trans (hs _),hn⟩

end LiftingProblem.BT3.Marked
