module
public import LiftingProblem.BT3FamilyPower

/-! # B. Matrix coefficients on sums of fibers -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

variable {n : ℕ}

def takeCoord (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) (n : ℕ) :
    Fiber B (F.power n) U →ₗ[k] (Fin n → Fiber B F U) :=
  LinearMap.pi fun i ↦ fiberMap (seen_out B F i) U

def assemble (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) (n : ℕ) :
    (Fin n → Fiber B F U) →ₗ[k] Fiber B (F.power n) U :=
  ∑ j : Fin n, (fiberMap (seen_into B F j) U).comp (LinearMap.proj j)

theorem block_coeff (r : corner B (F.power n)) (i j : Fin n) (x : Fiber B F U) :
    takeCoord B F U n (cornerAction B (F.power n) U r (fiberMap (seen_into B F j) U x)) i =
      cornerAction B F U (blocks B F n r i j) x :=
  let ⟨_,h⟩ := (floorSpace B F U).mkQ_surjective x
  h ▸ rfl

theorem blocks_act (r : corner B (F.power n)) (x : Fin n → Fiber B F U) (i : Fin n) :
    takeCoord B F U n (cornerAction B (F.power n) U r (assemble B F U n x)) i =
      ∑ j, cornerAction B F U (blocks B F n r i j) (x j) := by
  simp only [assemble,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ block_coeff r i j (x j)

theorem take_assemble (x : Fin n → Fiber B F U) :
    takeCoord B F U n (assemble B F U n x) = x := by
  have h := blocks_act (B := B) (F := F) 1 x
  rw [map_one,map_one] at h
  exact funext fun i ↦ (h i).trans (congrFun
    (DFunLike.congr_fun (map_one (mix (cornerAction B F U) n)) x) i)

theorem fiber_power_le [Module.Finite k A] (B : Set (Obj k A)) (F : Family W X)
    (U : Obj k A) (n : ℕ) :
    n * finrank k (Fiber B F U) ≤ finrank k (Fiber B (F.power n) U) := by
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    using finrank_le_finrank_of_surjective (f := takeCoord B F U n)
      (fun x ↦ ⟨_,take_assemble x⟩)


theorem discriminant {v r d : ℕ} (p : 0 < d)
    (h : ∀ n c : ℕ, n ≠ 0 → c * (n * v) < n*n*r + c*c*d) :
    v^2 < 4*r*d := by
  have e := h (2*d) v (by omega)
  rw [show v*(2*d*v) = v^2*d + v^2*d by ring,
    show 2*d*(2*d)*r = 4*r*d*d by ring,show v*v*d = v^2*d by ring] at e
  exact (Nat.mul_lt_mul_right p).mp (Nat.lt_of_add_lt_add_right e)

variable [IsSepClosed k] [Infinite k] [Module.Finite k A]

theorem fiber_strict (t : Torsion C) (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U) (F : Family W X) [Nontrivial X.V] :
    finrank k (Fiber B F U)^2 < 4 * finrank k (corner B F) * finrank k (Residue U) := by
  have : Nontrivial (Residue U) := ⟨(test_field m).exists_pair_ne⟩
  apply discriminant finrank_pos
  intro n c hn
  have : NeZero n := ⟨hn⟩
  have : Nontrivial (X.power n).V := inferInstanceAs (Nontrivial (Fin n → X.V))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left c (fiber_power_le B F U n))
    ((fiber_columns ra (t.power a n) m nf (F.power n) c).trans_le
      (Nat.add_le_add_right (corner_power_le B F n) _))

end Extension
end LiftingProblem.BT3.FinitePart
