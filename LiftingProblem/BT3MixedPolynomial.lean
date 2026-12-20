module

public import LiftingProblem.BT3MixedChart
public import LiftingProblem.BT3Diagonal
public import Mathlib.RingTheory.AdjoinRoot

/-! # Removing the one-variable factors and realizing the quotient in BT3 I4 -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked
open Polynomial Module
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def Mixed (k : Type u) [Field k] [Algebra k K] (P : K[X]) : Prop :=
  ∀ a : k[X], a ≠ 0 → IsCoprime P (a.map (algebraMap k K))

/-- A multiple, not an exact factorization, suffices for annihilators.
Minimizing the degree avoids any irreducibility base-change lemma. -/
theorem remove_pure (t : K) (ht : Transcendental k t) (P : K[X]) (hp : P ≠ 0)
    (diag : aeval t P = 0) :
    ∃ Q : K[X], Q ≠ 0 ∧ aeval t Q = 0 ∧ Mixed k Q ∧
      ∃ a : k[X], a ≠ 0 ∧ P ∣ Q * a.map (algebraMap k K) :=
  letI := Classical.typeDecidableEq K
  let φ := algebraMap k K
  let S := {Q : K[X] | Q ≠ 0 ∧ ∃ a : k[X], a ≠ 0 ∧ P ∣ Q * a.map φ}
  have hP : P ∈ S := ⟨hp,1,one_ne_zero,dvd_mul_right _ _⟩
  let ⟨Q,hQ,small⟩ := (measure Polynomial.natDegree).wf.has_min S ⟨P,hP⟩
  let ⟨a,ha,hd⟩ := hQ.2
  have hdiag : aeval t Q = 0 :=
    have he := aeval_eq_zero_of_dvd_aeval_eq_zero hd diag
    have hn := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr ha
    (mul_eq_zero.mp ((map_mul (aeval t) Q _).symm.trans he)).resolve_right
      (fun e ↦ hn ((aeval_map_algebraMap K t a).symm.trans e))
  ⟨Q,hQ.1,hdiag,fun b hb ↦
    let g := EuclideanDomain.gcd Q (b.map φ)
    let ⟨D,hD⟩ := EuclideanDomain.gcd_dvd_left Q (b.map φ)
    let ⟨z,hz⟩ := EuclideanDomain.gcd_dvd_right Q (b.map φ)
    have nz : g ≠ 0 ∧ D ≠ 0 := mul_ne_zero_iff.mp (hD ▸ hQ.1 : g*D ≠ 0)
    have hmem : D ∈ S :=
      ⟨nz.2,a*b,mul_ne_zero ha hb,hd.trans ⟨z,by
        rw [Polynomial.map_mul, show b.map φ = g*z from hz, show Q = g*D from hD]
        ring⟩⟩
    have u : IsUnit g := Classical.byContradiction fun nu ↦
      have pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h ↦
        nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree nz.1,h]; rfl))
      small D hmem (show D.natDegree < Q.natDegree from by
        rw [hD,natDegree_mul nz.1 nz.2]
        exact Nat.lt_add_of_pos_left pos)
    EuclideanDomain.gcd_isUnit_iff.mp u,hQ.2⟩

variable {Q : (RatFunc k)[X]}

theorem Mixed.unit (h : Mixed k Q) (a : k[X]) (ha : a ≠ 0) :
    IsUnit (aeval (AdjoinRoot.root Q) a) :=
  have hc := (h a ha).map (AdjoinRoot.mk Q)
  have eq : AdjoinRoot.mk Q (a.map (algebraMap k (RatFunc k))) = aeval (AdjoinRoot.root Q) a :=
    (AdjoinRoot.aeval_eq _).symm.trans (aeval_map_algebraMap _ _ _)
  isCoprime_zero_left.mp (by rwa [AdjoinRoot.mk_self,eq] at hc)

def Mixed.input (h : Mixed k Q) : RatFunc k →ₐ[k] AdjoinRoot Q :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (f := aeval (AdjoinRoot.root Q))
    (fun a ↦ h.unit a.val (mem_nonZeroDivisors_iff_ne_zero.mp a.property))

theorem Mixed.input_map (h : Mixed k Q) (a : k[X]) :
    h.input (algebraMap k[X] (RatFunc k) a) = aeval (AdjoinRoot.root Q) a :=
  IsLocalization.lift_eq (g := (aeval (R := k) (AdjoinRoot.root Q)).toRingHom)
    (M := nonZeroDivisors k[X])
    (fun b ↦ h.unit b.val (mem_nonZeroDivisors_iff_ne_zero.mp b.property)) a

theorem Mixed.input_X (h : Mixed k Q) :
    h.input RatFunc.X = AdjoinRoot.root Q :=
  (congrArg h.input RatFunc.algebraMap_X.symm).trans ((h.input_map X).trans (aeval_X _))

theorem diagonal (h : Mixed k Q) (hd : aeval (RatFunc.X : RatFunc k) Q = 0) :
    ∃ ε : AdjoinRoot Q →ₐ[RatFunc k] RatFunc k, ∀ z, ε (h.input z) = z :=
  let ε := AdjoinRoot.liftAlgHom Q (AlgHom.id (RatFunc k) _) RatFunc.X
    (show Q.eval₂ (RingHom.id _) _ = 0 from hd)
  have e : ε (AdjoinRoot.root Q) = RatFunc.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  let g := (ε.restrictScalars k).comp h.input
  have eq : g = AlgHom.id k (RatFunc k) :=
    IsLocalization.algHom_ext (nonZeroDivisors k[X]) (AlgHom.ext fun a ↦
      calc
        g (algebraMap k[X] (RatFunc k) a) =
            (ε.restrictScalars k) (aeval (AdjoinRoot.root Q) a) :=
          congrArg (ε.restrictScalars k) (h.input_map a)
        _ = aeval (RatFunc.X : RatFunc k) a :=
          (aeval_algHom_apply (ε.restrictScalars k) _ a).symm.trans
            (congrArg (fun z ↦ aeval z a) e)
        _ = _ := RatFunc.aeval_X_left_eq_algebraMap a)
  ⟨ε,fun z ↦ DFunLike.congr_fun eq z⟩

theorem mixed_curve (h : Mixed k Q) (hn : Q ≠ 0) (hd : aeval (RatFunc.X : RatFunc k) Q = 0)
    (T : Subalgebra k (RatFunc k)) (fg : T.FG) (ht : RatFunc.X ∈ T) :
    ∃ (d : ℕ) (C : Chart k (RatFunc k) (Fin 5)) (E : Curve C (AdjoinRoot Q) (Fin (d+1))),
      C.t = RatFunc.X ∧ T ≤ C.R ∧ (C.D none).FG ∧ PowerBasis E ∧
        E.σ C.t = AdjoinRoot.root Q :=
  let b := AdjoinRoot.powerBasis hn
  haveI : Module.Finite (RatFunc k) (AdjoinRoot Q) := Module.Finite.of_basis b.basis
  haveI := IsArtinianRing.of_finite (RatFunc k) (AdjoinRoot Q)
  let ⟨w⟩ := prepare _ RatFunc.transcendental_X h.input T fg ht
  let ⟨ε,diag⟩ := diagonal h hd
  have gen : Algebra.adjoin (RatFunc k) ({h.input RatFunc.X} : Set (AdjoinRoot Q)) = ⊤ :=
    h.input_X.symm ▸ AdjoinRoot.adjoinRoot_eq_top
  have pos : 0 < b.dim := natDegree_pos_of_aeval_root hn hd (fun _ e ↦ e)
  let ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let e := finCongr he.symm
  let v := b.basis.reindex e.symm
  have hv : ∀ i, v i = h.input RatFunc.X ^ i.val := fun i ↦
    (Basis.reindex_apply _ _ _).trans ((b.basis_eq_pow _).trans
      (congrArg (· ^ i.val) h.input_X.symm))
  ⟨d,w.C,w.curve ε diag gen v hv,w.same,w.contains,w.fg none,w.power ε diag gen v hv,
    (congrArg h.input w.same).trans h.input_X⟩

end LiftingProblem.BT3.Marked
