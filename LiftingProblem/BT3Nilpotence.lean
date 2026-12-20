module

public import LiftingProblem.BT3Generic
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Nilpotence on arbitrary sums in BT3 §36.2

Maps factoring through a direct sum of copies of W advance the tests by
maps into W one step down its endomorphism radical filtration. Finite length
is only required of W. No finiteness of the sources or targets is assumed.
-/

@[expose] public section

namespace LiftingProblem.BT3

open Module LinearMap Submodule

universe u v t w

variable {A : Type u} [Ring A] {W : Type v} [AddCommGroup W] [Module A W]

/-- The n-th power of J(End W) applied to W. -/
noncomputable def layer (A : Type u) (W : Type v) [Ring A] [AddCommGroup W] [Module A W] :
    ℕ → Submodule (Module.End A W) W
  | 0 => ⊤
  | n + 1 => Ring.jacobson (Module.End A W) • layer A W n

theorem layer_smul (a : A) (n : ℕ) : ∀ x ∈ layer A W n, a • x ∈ layer A W n :=
  Nat.rec (motive := fun j ↦ ∀ x ∈ layer A W j, a • x ∈ layer A W j)
    (fun _ _ ↦ Submodule.mem_top)
    (fun j ih _ hx ↦
      Submodule.smul_induction_on (p := fun x ↦ a • x ∈ layer A W (j+1))
        (show _ ∈ Ring.jacobson (Module.End A W) • layer A W j from hx)
        (fun f hf x h ↦ (map_smul f a x) ▸
          (show f (a • x) ∈ layer A W (j+1) from Submodule.smul_mem_smul hf (ih x h)))
        (fun x y h g ↦ (smul_add a x y).symm ▸ (layer A W (j+1)).add_mem h g)) n

/-- The same filtration, viewed in the submodule lattice for the original algebra. -/
noncomputable def layerA (A : Type u) (W : Type v) [Ring A] [AddCommGroup W] [Module A W]
    (n : ℕ) : Submodule A W where
  carrier := ↑(layer A W n)
  add_mem' := (layer A W n).add_mem
  zero_mem' := (layer A W n).zero_mem
  smul_mem' := fun a {x} ↦ layer_smul a n x

section Length

variable [IsArtinian A W] [IsNoetherian A W] [IsNoetherian (Module.End A W) W]

private theorem step_lt {n : ℕ} {x : W} (hx : x ∈ layer A W n) (hne : x ≠ 0) :
    (Order.height (layerA A W (n+1))).toNat < (Order.height (layerA A W n)).toNat :=
  have hn : layer A W n ≠ ⊥ := fun h ↦ hne ((Submodule.mem_bot _).mp (h ▸ hx))
  have h := Submodule.FG.jacobson_smul_lt hn (IsNoetherian.noetherian _)
  have hl : layerA A W (n+1) < layerA A W n :=
    lt_of_le_not_ge (fun _ he ↦ h.le he) (fun hg ↦ h.not_ge fun _ he ↦ hg he)
  ENat.natCast_lt_natCast.mp
    ((ENat.natCast_toNat (layerA A W (n+1)).height_lt_top.ne).trans_lt
      ((Submodule.height_strictMono hl).trans_eq (ENat.natCast_toNat
        (layerA A W n).height_lt_top.ne).symm))

private theorem step_count {x : W} (hne : x ≠ 0) (n : ℕ) :
    x ∈ layer A W n →
    (Order.height (layerA A W n)).toNat + n ≤ (Module.length A W).toNat :=
  Nat.rec (motive := fun j ↦ x ∈ layer A W j →
    (Order.height (layerA A W j)).toNat + j ≤ (Module.length A W).toNat)
    (fun _ ↦ (congrArg ENat.toNat (Module.length_eq_height A W).symm).le)
    (fun j ih hj ↦
      have hprev : x ∈ layer A W j :=
        Submodule.smul_le_right (I := Ring.jacobson (Module.End A W)) hj
      have h₁ : (Order.height (layerA A W j.succ)).toNat <
          (Order.height (layerA A W j)).toNat := step_lt hprev hne
      have h₂ := ih hprev
      by omega) n

theorem layer_vanishes {x : W} (hx : x ∈ layer A W (Module.length A W).toNat) : x = 0 :=
  Classical.byContradiction fun hne ↦
    have h₁ := step_lt hx hne
    have h₂ := step_count hne _ hx
    by omega

end Length

section Factorization

variable {X Y : Type t} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y]

/-- Factoring through a summand of an arbitrary sum is equivalent to
factoring through the ambient sum itself. Its index has its own universe. -/
def Through (W : Type v) [AddCommGroup W] [Module A W] (f : X →ₗ[A] Y) : Prop :=
  ∃ (I : Type w) (a : X →ₗ[A] (I →₀ W)) (b : (I →₀ W) →ₗ[A] Y), f = b.comp a

/-- All composites W → X → W act radically on W. -/
def Controlled (A : Type u) [Ring A] (W : Type v) [AddCommGroup W] [Module A W]
    (X : Type t) [AddCommGroup X] [Module A X] : Prop :=
  ∀ (p : X →ₗ[A] W) (g : W →ₗ[A] X), p.comp g ∈ Ring.jacobson (Module.End A W)

/-- The n-th test consists of all evaluations by maps into W. -/
def Test (A : Type u) [Ring A] (W : Type v) [AddCommGroup W] [Module A W]
    {X : Type t} [AddCommGroup X] [Module A X] (n : ℕ) (x : X) : Prop :=
  ∀ p : X →ₗ[A] W, p x ∈ layer A W n

/-- One factor advances every test simultaneously. Only the support of
the individual vector a x is finite. -/
theorem Through.advance {n : ℕ} {f : X →ₗ[A] Y}
    (hf : Through.{u,v,t,w} W f) (hc : Controlled A W Y) {x : X} (hx : Test A W n x) :
    Test A W (n+1) (f x) :=
  match f, hf with
  | _, ⟨I, a, b, rfl⟩ => fun p ↦
    let y := a x
    have hs : ∑ i ∈ y.support, (p.comp b) (Finsupp.single i (y i)) ∈ layer A W (n+1) :=
      (layer A W (n+1)).sum_mem fun i _ ↦
        Submodule.smul_mem_smul (hc p (b.comp (Finsupp.lsingle i)))
          (hx ((Finsupp.lapply i).comp a))
    have he : (p.comp b) y = ∑ i ∈ y.support, (p.comp b) (Finsupp.single i (y i)) :=
      (congrArg (p.comp b) (Finsupp.sum_single y).symm).trans
        (map_sum _ (fun i ↦ Finsupp.single i (y i)) y.support)
    show (p.comp b) y ∈ layer A W (n+1) from he.symm ▸ hs

theorem Through.kill [IsArtinian A W] [IsNoetherian A W] [IsNoetherian (Module.End A W) W]
    {f : X →ₗ[A] Y} (hf : Through.{u,v,t,w} W f)
    {x : X} (hx : Test A W (Module.length A W).toNat x) : f x = 0 :=
  match f, hf with
  | _, ⟨_, a, b, rfl⟩ =>
    have ha : a x = 0 :=
      Finsupp.ext fun i ↦ layer_vanishes (hx ((Finsupp.lapply i).comp a))
    (congrArg b ha).trans (map_zero b)

/-- A path of actual factorizations, with varying modules between the arrows. -/
inductive Composite (A : Type u) [Ring A] (W : Type v) [AddCommGroup W] [Module A W]
    (X : Type t) [AddCommGroup X] [Module A X] :
    ℕ → {Y : Type t} → [AddCommGroup Y] → [Module A Y] → (X →ₗ[A] Y) → Prop where
  | start : Composite A W X 0 (LinearMap.id : X →ₗ[A] X)
  | step {n : ℕ} {Y Z : Type t} [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
      {f : X →ₗ[A] Y} {g : Y →ₗ[A] Z} (prev : Composite A W X n f)
      (hg : Through.{u,v,t,w} W g) (hc : Controlled A W Z) :
      Composite A W X (n+1) (g.comp f)

theorem Composite.test {n : ℕ} {f : X →ₗ[A] Y} (h : Composite.{u,v,t,w} A W X n f) (x : X) :
    Test A W n (f x) :=
  Composite.rec (motive := fun m {_} _ _ a _ ↦ Test A W m (a x))
    (fun _ ↦ Submodule.mem_top) (fun _ hg hc ih ↦ hg.advance hc ih) h

/-- Equation (36.3). After length W arrows, one more factor through any sum
of W vanishes. There is no endomorphism or finiteness requirement on this last target. -/
theorem Composite.zero_after [IsArtinian A W] [IsNoetherian A W]
    [IsNoetherian (Module.End A W) W] {Z : Type t} [AddCommGroup Z] [Module A Z]
    {f : X →ₗ[A] Y} {g : Y →ₗ[A] Z}
    (h : Composite.{u,v,t,w} A W X (Module.length A W).toNat f)
    (hg : Through.{u,v,t,w} W g) : g.comp f = 0 :=
  LinearMap.ext fun x ↦ hg.kill (h.test x)

theorem Through.pow_zero [IsArtinian A W] [IsNoetherian A W] [IsNoetherian (Module.End A W) W]
    {f : Module.End A X} (hf : Through.{u,v,t,w} W f) (hc : Controlled A W X) :
    f ^ ((Module.length A W).toNat + 1) = 0 :=
  have h : ∀ n : ℕ, Composite.{u,v,t,w} A W X n (f ^ n) :=
    Nat.rec (motive := fun n ↦ Composite.{u,v,t,w} A W X n (f ^ n))
      ((_root_.pow_zero f).symm ▸ Composite.start)
      (fun n ih ↦ (pow_succ' f n).symm ▸ Composite.step ih hf hc)
  (pow_succ' f _).trans ((h _).zero_after hf)

end Factorization

/-- Applying the two finite Hom tests of §36.2 to the generic object gives
the radical condition on all composites, including arbitrary incoming maps. -/
theorem MinimalTwist.controlled (k : Type*) [Field k] [Algebra k A] [Module k W]
    [IsScalarTower k A W] [Module.Finite k W] {σ : A →+* A} [RingHomInvPair σ σ]
    (h : MinimalTwist σ W) : Controlled A (radicalImage A W) W :=
  have ht := (h.genericControl k).2.2
  fun p g ↦
    let a := g.codRestrict (radicalImage A W) fun x ↦ ht.1 g (g.mem_range_self x)
    Ideal.mul_mem_right a _ (ht.2 p)

section EndomorphismRing

variable {X : Type t} [AddCommGroup X] [Module A X]

/-- The uniform exponent applies to the ideal power, not just to powers of one map. -/
theorem test_ideal_pow (hc : Controlled A W X) {I : Ideal (Module.End A X)} [I.IsTwoSided]
    (hI : ∀ f ∈ I, Through.{u,v,t,w} W f) (n : ℕ) :
    ∀ f ∈ I ^ n, ∀ x, Test A W n (f x) :=
  Nat.rec (motive := fun j ↦ ∀ f ∈ I ^ j, ∀ x, Test A W j (f x))
    (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun j ih _ hf x p ↦
      Submodule.mul_induction_on (C := fun g : Module.End A X ↦ p (g x) ∈ layer A W (j+1))
        (show _ ∈ I * I ^ j from (Ideal.IsTwoSided.pow_succ (I := I) j) ▸ hf)
        (fun g hg a ha ↦ (hI g hg).advance hc (ih a ha x) p)
        (fun g a hg ha ↦ (map_add p (g x) (a x)).symm ▸ (layer A W (j+1)).add_mem hg ha)) n

variable [IsArtinian A W] [IsNoetherian A W] [IsNoetherian (Module.End A W) W]

theorem ideal_pow_zero (hc : Controlled A W X) {I : Ideal (Module.End A X)} [I.IsTwoSided]
    (hI : ∀ f ∈ I, Through.{u,v,t,w} W f) :
    I ^ ((Module.length A W).toNat + 1) = ⊥ :=
  (Ideal.IsTwoSided.pow_succ (I := I) _).trans (eq_bot_iff.mpr (Ideal.mul_le.mpr
    fun f hf g hg ↦ (Submodule.mem_bot _).mpr
      (LinearMap.ext fun x ↦ (hI f hf).kill (test_ideal_pow hc hI _ g hg x))))

/-- Semiprimitive quotient with specified kernel. This identifies the
whole Jacobson radical even for a noncommutative endomorphism ring. -/
theorem radical_eq_kernel {O : Type*} [Ring O] (ρ : Module.End A X →+* O)
    (hs : Function.Surjective ρ) (ho : Ring.jacobson O = ⊥) (hc : Controlled A W X)
    (hk : ∀ f, ρ f = 0 → Through.{u,v,t,w} W f) :
    Ring.jacobson (Module.End A X) = RingHom.ker ρ :=
  haveI : RingHomSurjective ρ := ⟨hs⟩
  le_antisymm
    (fun _ h ↦ RingHom.mem_ker.mpr ((Submodule.mem_bot _).mp
      (ho ▸ Ideal.mem_comap.mp (Ring.le_comap_jacobson ρ h))))
    (fun _ h ↦ radical_of_left_nil fun g ↦
      ⟨_, (hk _ (RingHom.mem_ker.mp ((RingHom.ker ρ).mul_mem_left g h))).pow_zero hc⟩)

/-- A module is nonzero and has no nontrivial internal direct-sum decomposition. -/
def Indecomposable (A : Type u) [Ring A] (X : Type t) [AddCommGroup X] [Module A X] : Prop :=
  Nontrivial X ∧ ∀ P Q : Submodule A X, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- §36.3. For indecomposability one only needs an endomorphism map to an
order contained in a division algebra. Surjectivity is unnecessary. -/
theorem indecomposable_of_quotient [Nontrivial X] {O : Type*} [Ring O] [NoZeroDivisors O]
    (ρ : Module.End A X →+* O) (hc : Controlled A W X)
    (hk : ∀ f, ρ f = 0 → Through.{u,v,t,w} W f) : Indecomposable A X :=
  have hz : ∀ f : Module.End A X, IsIdempotentElem f → ρ f = 0 → f = 0 :=
    fun f h he ↦ h.eq_zero_of_isNilpotent ⟨_, (hk f he).pow_zero hc⟩
  ⟨inferInstance, fun P Q hp ↦
    let e := P.projection Q hp
    have he : IsIdempotentElem e := Submodule.isIdempotentElem_projection hp
    have hρ : ρ e * ρ (1-e) = 0 :=
      (map_mul ρ e (1-e)).symm.trans
        ((congrArg ρ ((mul_sub e 1 e).trans (sub_eq_zero.mpr ((mul_one e).trans he.eq.symm)))).trans
          (map_zero ρ))
    (mul_eq_zero.mp hρ).imp
      (fun h ↦ (Submodule.range_projection hp).symm.trans
        (LinearMap.range_eq_bot.mpr (hz e he h)))
      (fun h ↦ (Submodule.ker_projection hp).symm.trans
        (LinearMap.ker_eq_bot.mpr
          ((Module.End.isUnit_iff e).mp ((sub_eq_zero.mp (hz _ he.one_sub h)) ▸ isUnit_one)).1))⟩

theorem Through.not_equiv [Nontrivial X] {Y : Type t} [AddCommGroup Y] [Module A Y]
    {e : X ≃ₗ[A] Y} (hf : Through.{u,v,t,w} W e.toLinearMap) (hc : Controlled A W X) :
    False :=
  have hid : Through.{u,v,t,w} W (1 : Module.End A X) :=
    match hf with
    | ⟨I, a, b, he⟩ =>
      ⟨I, a, e.symm.toLinearMap.comp b, LinearMap.ext fun x ↦
        (e.symm_apply_apply x).symm.trans (congrArg e.symm (LinearMap.congr_fun he x))⟩
  one_ne_zero ((one_pow _).symm.trans (hid.pow_zero hc))

end EndomorphismRing

end LiftingProblem.BT3
