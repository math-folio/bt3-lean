module
public import LiftingProblem.BT3TwoActions

/-! # B. The matrix test on a radical layer -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {L D E : Type u} [Field L] [Field D] [Field E]
  [Algebra k L] [Algebra k D] [Algebra k E]

abbrev Square (L : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) L
abbrev Mats (E : Type u) (m n c : ℕ) := Fin m → Matrix (Fin n) (Fin c) E

def leftMatLin (i : L →ₐ[k] E) (m n c : ℕ) :
    Square L n →ₗ[k] Module.End k (Mats E m n c) :=
    { toFun := fun a ↦ {
        toFun := fun v t ↦ i.mapMatrix a * v t
        map_add' := fun v w ↦ funext fun b ↦ Matrix.mul_add (i.mapMatrix a) (v b) (w b)
        map_smul' := fun t v ↦ funext fun j ↦ Matrix.mul_smul (i.mapMatrix a) t (v j) }
      map_add' := fun a b ↦ LinearMap.ext fun v ↦ funext fun t ↦ by
        change i.mapMatrix (a+b) * v t = i.mapMatrix a * v t + i.mapMatrix b * v t
        rw [map_add,Matrix.add_mul]
      map_smul' := fun a b ↦ LinearMap.ext fun v ↦ funext fun t ↦ by
        change i.mapMatrix (a • b) * v t = a • (i.mapMatrix b * v t)
        rw [map_smul,Matrix.smul_mul] }

def leftMat (i : L →ₐ[k] E) (m n c : ℕ) :
    Square L n →ₐ[k] Module.End k (Mats E m n c) :=
  AlgHom.ofLinearMap (leftMatLin i m n c)
    (LinearMap.ext fun v ↦ funext fun t ↦ by
      change i.mapMatrix 1 * v t = v t
      rw [map_one,Matrix.one_mul])
    (by
      intro a b
      apply LinearMap.ext
      intro v
      funext t
      change i.mapMatrix (a*b) * v t = i.mapMatrix a * (i.mapMatrix b * v t)
      rw [map_mul,Matrix.mul_assoc])

def rightMatLin (j : D →ₐ[k] E) (m n c : ℕ) :
    Square D c →ₗ[k] Module.End k (Mats E m n c) :=
    { toFun := fun a ↦ {
        toFun := fun v t ↦ v t * (j.mapMatrix a).transpose
        map_add' := fun v w ↦ funext fun b ↦ Matrix.add_mul (v b) (w b) (j.mapMatrix a).transpose
        map_smul' := fun t v ↦ funext fun b ↦ Matrix.smul_mul t (v b) (j.mapMatrix a).transpose }
      map_add' := fun a b ↦ LinearMap.ext fun v ↦ funext fun t ↦ by
        change v t * (j.mapMatrix (a+b)).transpose =
          v t * (j.mapMatrix a).transpose + v t * (j.mapMatrix b).transpose
        rw [map_add,Matrix.transpose_add,Matrix.mul_add]
      map_smul' := fun a b ↦ LinearMap.ext fun v ↦ funext fun t ↦ by
        change v t * (j.mapMatrix (a • b)).transpose = a • (v t * (j.mapMatrix b).transpose)
        rw [map_smul,Matrix.transpose_smul,Matrix.mul_smul] }

def rightMat (j : D →ₐ[k] E) (m n c : ℕ) :
    Square D c →ₐ[k] Module.End k (Mats E m n c) :=
  AlgHom.ofLinearMap (rightMatLin j m n c)
    (LinearMap.ext fun v ↦ funext fun t ↦ by
      change v t * (j.mapMatrix 1).transpose = v t
      rw [map_one,Matrix.transpose_one,Matrix.mul_one])
    (by
      intro a b
      apply LinearMap.ext
      intro v
      funext t
      change v t * (j.mapMatrix (a*b)).transpose =
        (v t * (j.mapMatrix b).transpose) * (j.mapMatrix a).transpose
      rw [map_mul,Matrix.transpose_mul,Matrix.mul_assoc])

def layerAction (i : L →ₐ[k] E) (j : D →ₐ[k] E) (m n c : ℕ) :
    Actions k (Square L n) (Square D c) (Mats E m n c) :=
  ⟨leftMat i m n c,rightMat j m n c,fun a b ↦ LinearMap.ext fun v ↦ funext fun t ↦
    (Matrix.mul_assoc (i.mapMatrix a) (v t) (j.mapMatrix b).transpose).symm⟩

variable [Module.Finite k L] [Module.Finite k D] [Module.Finite k E] [Infinite k]

theorem layer_test (i : L →ₐ[k] E) (j : D →ₐ[k] E) (m n c : ℕ) (pos : n ≠ 0)
    (h : (layerAction i j m n c).Orbits) :
    m * (n*c*finrank k E) < n*n*finrank k L + c*c*finrank k D := by
  have : NeZero n := ⟨pos⟩
  have e := Actions.dimension _ h
  simpa only [Mats,Square,finrank_pi_fintype,finrank_matrix,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using e

theorem layer_strict (i : L →ₐ[k] E) (j : D →ₐ[k] E) {m : ℕ}
    (h : ∀ n c, (layerAction i j m n c).Orbits) :
    (m * finrank k E)^2 < 4 * finrank k L * finrank k D := by
  have pd : 0 < finrank k D := finrank_pos
  let d := finrank k D
  let f := finrank k E
  let l := finrank k L
  have t := layer_test i j m (2*d) (m*f) (by unfold d; omega) (h _ _)
  change m * (2*d*(m*f)*f) < 2*d*(2*d)*l + m*f*(m*f)*d at t
  rw [show m * (2*d*(m*f)*f) = (m*f)^2*d + (m*f)^2*d by ring,
    show 2*d*(2*d)*l = 4*l*d*d by ring,show m*f*(m*f)*d = (m*f)^2*d by ring] at t
  exact (Nat.mul_lt_mul_right pd).mp (Nat.lt_of_add_lt_add_right t)

theorem layer_simple (i : L →ₐ[k] E) (j : D →ₐ[k] E) {m : ℕ} (p : 0 < m)
    (h : ∀ n c, (layerAction i j m n c).Orbits) : m = 1 := by
  have a := finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective
  have b := finrank_le_finrank_of_injective (f := j.toLinearMap) j.injective
  have t := layer_strict i j h
  by_contra n
  have r : 2 ≤ m := by omega
  apply t.not_ge
  calc
    _ ≤ 4 * finrank k E * finrank k E := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b
    _ = (2 * finrank k E)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ r) _

end Subspace
end LiftingProblem.BT3.FinitePart
