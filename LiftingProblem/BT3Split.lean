module

public import LiftingProblem.BT3SplitChains

/-! # BT3 for commutative finite-dimensional algebras with rational closed points -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3
open Module Cardinal
universe u

/-- An infinite family of pairwise nonisomorphic nonzero finite-dimensional
indecomposables. Only a countable subfamily is needed. -/
def RepInfinite (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (X : ℕ → Type u) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module k (X i))
    (_ : ∀ i, Module A (X i)) (_ : ∀ i, IsScalarTower k A (X i)),
    (∀ i, Module.Finite k (X i)) ∧ (∀ i, Indecomposable A (X i)) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[A] X j)

def RationalPoints (k A : Type u) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ I : Ideal A, I.IsMaximal → ∃ ε : A →ₐ[k] k, RingHom.ker ε = I

namespace Split
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]

theorem rational_of_closed [IsAlgClosed k] : RationalPoints k A :=
  fun I _hI ↦
    letI := Ideal.Quotient.field I
    let φ : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
    let q := Ideal.Quotient.mkₐ k I
    ⟨φ.comp q,(RingHom.ker_comp_of_injective q.toRingHom φ.toRingHom.injective).trans
      (Ideal.Quotient.mkₐ_ker k I)⟩

theorem tangent_of_infinite (split : RationalPoints k A) (inf : RepInfinite k A) :
    ∃ ε : A →ₐ[k] k, 2 ≤ finrank k (RingHom.ker ε).Cotangent := by
  classical
  by_contra bad
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  let P := {I : Ideal A // I.IsMaximal}
  have : Finite P := (IsArtinianRing.setOfPred_isMaximal_finite A).to_subtype
  choose ε he using (fun p : P ↦ split p.val p.property)
  have thin (p : P) : finrank k (RingHom.ker (ε p)).Cotangent ≤ 1 :=
    Nat.le_of_not_gt (fun h ↦ bad ⟨ε p,h⟩)
  choose t ht gen using fun p : P ↦ cotangent_generator _ (thin p)
  choose b hb using fun p : P ↦ stable_bound (RingHom.ker (ε p))
  obtain ⟨X,add,modK,modA,tower,finite,ind,sep⟩ := inf
  have : ∀ i, Module.Finite k (X i) := finite
  have tags (i : ℕ) : ∃ z : (p : P) × Fin (b p),
      (RingHom.ker (ε z.1))^(b z.1) ≤ annihilator A (X i) ∧ HasLength (t z.1) z.2.val (X i) := by
    have : IsArtinian A (X i) := isArtinian_of_tower k inferInstance
    have : IsNoetherian A (X i) := isNoetherian_of_tower k inferInstance
    obtain ⟨I,hm,n,hn⟩ := support (ind i)
    let p : P := ⟨I,hm⟩
    have kill : (RingHom.ker (ε p))^(b p) ≤ annihilator A (X i) :=
      (hb p n).trans (by rw [he]; exact hn)
    obtain ⟨j,hj⟩ := length_exists _ _ (ht p) kill (ind i).1
    exact ⟨⟨p,j⟩,kill,hj⟩
  choose tag code using tags
  have inj : Function.Injective tag := fun i j eq ↦
    have hj : (RingHom.ker (ε (tag i).1))^(b (tag i).1) ≤ annihilator A (X j) ∧
        HasLength (t (tag i).1) (tag i).2.val (X j) := by rw [eq]; exact code j
    Classical.byContradiction fun h ↦ sep i j h (same_length _ _ (ht _) (gen _)
      (code i).1 hj.1 (code i).2 hj.2 (ind i) (ind j))
  exact (Finite.of_injective tag inj).not_infinite inferInstance

theorem maximum (split : RationalPoints k A) (inf : RepInfinite k A) (ι : Type u)
    [Infinite ι] : Triple.Maximum k A ι :=
  let ⟨ε,h⟩ := tangent_of_infinite split inf
  Double.maximum_of_tangent ε h ι

theorem maximum_of_closed [IsAlgClosed k] (inf : RepInfinite k A) (ι : Type u)
    [Infinite ι] : Triple.Maximum k A ι :=
  maximum rational_of_closed inf ι


/-- Simson's size conclusion, with no bound on the field. -/
theorem arbitrarily_large (split : RationalPoints k A) (inf : RepInfinite k A)
    (μ : Cardinal.{u}) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module k X) (_ : Module A X)
      (_ : IsScalarTower k A X), Indecomposable A X ∧ μ < Module.rank k X ∧ μ < #X :=
  let κ := 2 ^ max μ ℵ₀
  have hi : μ < κ := (le_max_left _ _).trans_lt (cantor _)
  have : Infinite κ.out := Cardinal.infinite_iff.mpr
    ((le_max_right _ _).trans ((cantor _).le.trans (mk_out κ).ge))
  let ⟨X,add,modK,modA,tower,dim,ind,_⟩ := (maximum split inf κ.out).1
  ⟨X 0,add _,modK _,modA _,tower _,ind 0,hi.trans_eq ((dim 0).trans (mk_out κ)).symm,
    hi.trans_le ((mk_out κ).ge.trans ((le_max_left _ _).trans (card_of_rank (dim 0)).ge))⟩

end Split
end LiftingProblem.BT3
