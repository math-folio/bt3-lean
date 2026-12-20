module
public import LiftingProblem.BT3HeadMatrix

/-! # B. One generating space for several independent rows -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace
variable {ι : Type} [Fintype ι] {R V : ι → Type u} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {D : Type u} [Ring D] [Algebra k D]
  (l : ∀ i, R i →ₐ[k] Module.End k (V i)) (d : ∀ i, D →ₐ[k] Module.End k (V i)) (n : ι → ℕ)

abbrev RowSpace (V : ι → Type u) (n : ι → ℕ) := ∀ i, Fin (n i) → V i
abbrev RowRing (R : ι → Type u) (n : ι → ℕ) := ∀ i, Square (R i) (n i)

def rowOperators : (∀ i, Module.End k (V i)) →ₐ[k] Module.End k (∀ i, V i) where
  toFun f := LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def rowLeft : RowRing R n →ₐ[k] Module.End k (RowSpace V n) :=
  rowOperators.comp (AlgHom.pi fun i ↦
    (mix (l i) (n i)).comp (Pi.evalAlgHom k (fun j ↦ Square (R j) (n j)) i))

def rowRight : D →ₐ[k] Module.End k (RowSpace V n) :=
  rowOperators.comp (AlgHom.pi fun i ↦ copies (d i) (n i))

omit [Fintype ι] in
theorem rows_commute (h : ∀ i r s, Commute (l i r) (d i s)) (r : RowRing R n) (s : D) :
    Commute (rowLeft l n r) (rowRight d n s) :=
  LinearMap.ext fun x ↦ funext fun i ↦
    DFunLike.congr_fun (commute_copies (l i) (d i) (h i) (n i) (r i) s).eq (x i)

def Several (c : ℕ) : Prop :=
  ∀ x : ℕ → Fin c → RowSpace V n, ∃ e : ℕ ↪ ℕ,
    ∀ p q, ∃ (r : (RowRing R n)ˣ) (s : Square D c), ∀ i b z,
      ∑ j, l i (r.val i z j) (x (e q) b i j) = ∑ j, d i (s b j) (x (e p) j i z)

theorem several_bound [Infinite k] [∀ i, Module.Finite k (V i)] [∀ i, Module.Finite k (R i)]
    [Module.Finite k D] [Nontrivial (RowRing R n)] (h : ∀ i r s, Commute (l i r) (d i s))
    {c : ℕ} (o : Several l d n c) :
    c * (∑ i, n i * finrank k (V i)) <
      (∑ i, n i * n i * finrank k (R i)) + c*c*finrank k D := by
  have t : (columns (rowLeft l n) (rowRight d n) (rows_commute l d n h) c).Orbits := by
    intro x
    obtain ⟨e,m⟩ := o x
    refine ⟨e,fun p q ↦ ?_⟩
    obtain ⟨r,s,a⟩ := m p q
    refine ⟨r,s,funext fun b ↦ funext fun i ↦ funext fun z ↦ ?_⟩
    change ∑ j, l i (r.val i z j) (x (e q) b i j) =
      (∑ j, rowRight d n (s b j) (x (e p) j)) i z
    rw [Finset.sum_apply,Finset.sum_apply]
    exact a i b z
  simpa only [RowSpace,RowRing,Square,finrank_pi_fintype,finrank_matrix,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] using Actions.dimension _ t

end Subspace
end LiftingProblem.BT3.FinitePart
