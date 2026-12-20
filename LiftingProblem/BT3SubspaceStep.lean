module
public import LiftingProblem.BT3Seen

/-! # A5. From the one-point subspace problem to the arbitrary-field assertion -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def tests (s : Finset (IndecTypes W)) : Set (Obj k A) :=
  {X | ∃ i ∈ s, i.out.val = X}

theorem tests_le (s : Finset (IndecTypes W)) : tests s ⊆ W := by
  rintro _ ⟨i,_,rfl⟩
  exact i.out.property.1

theorem tests_insert (s : Finset (IndecTypes W)) [DecidableEq (IndecTypes W)]
    (i : IndecTypes W) : tests (insert i s) = insert i.out.val (tests s) := by
  ext X
  simp only [tests,Set.mem_ofPred_eq,Set.mem_insert_iff,Finset.mem_insert]
  constructor
  · rintro ⟨j,e | e,rfl⟩
    · exact Or.inl (congrArg (fun t : IndecTypes W ↦ t.out.val) e)
    · exact Or.inr ⟨j,e,rfl⟩
  · rintro (rfl | ⟨j,t,rfl⟩)
    · exact ⟨i,Or.inl rfl,rfl⟩
    · exact ⟨j,Or.inr t,rfl⟩

def Initial (s : Finset (IndecTypes W)) :=
  ∀ i ∈ s, ∀ j : IndecTypes W, j.out.val.dim < i.out.val.dim → j ∈ s

theorem tests_finite [Module.Finite k A] (step : OnePointStep k) (t : Torsion C)
    (w : Wide W) (fin : ¬ InfiniteType C) (nf : NF C W)
    (s : Finset (IndecTypes W)) (h : Initial s) : FiniteOn C W (tests s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases z : s.Nonempty
    · obtain ⟨i,m,mx⟩ := Finset.exists_max_image s (fun j ↦ j.out.val.dim) z
      let U := i.out.val
      have l : Initial (s.erase i) := by
        intro j b a d
        have y := (Finset.mem_erase.mp b).2
        exact Finset.mem_erase.mpr ⟨fun e ↦ (mx j y).not_gt (e ▸ d),h j y a d⟩
      have prev := ih (s.erase i) (Finset.erase_ssubset m) l
      have u : U ∈ W := i.out.property.1
      have known : ∀ R ∈ W, Indecomposable A R.V → R.dim < U.dim →
          ∃ S ∈ tests (s.erase i), Nonempty (R.V ≃ₗ[A] S.V) := by
        intro R r a lt
        let j : IndecTypes W := Quotient.mk _ ⟨R,r,a⟩
        obtain ⟨e⟩ : Nonempty (j.out.val.V ≃ₗ[A] R.V) := Quotient.exact (Quotient.out_eq j)
        have d : j.out.val.dim < i.out.val.dim := (e.restrictScalars k).finrank_eq.trans_lt lt
        have ne : j ≠ i := fun eq ↦ (lt_irrefl i.out.val.dim) (eq ▸ d)
        exact ⟨_,⟨j,Finset.mem_erase.mpr ⟨ne,h i m j d⟩,rfl⟩,⟨e.symm⟩⟩
      have r : ResidueAction C W (tests (s.erase i)) U :=
        fun _ _ _ p n ↦ radical_zero w u known p n
      have q := step A C W _ t w (tests_le _) U u i.out.property.2 r prev
        (point_nf (tests_le _) u nf)
      have eq : tests s = insert U (tests (s.erase i)) :=
        (congrArg tests (Finset.insert_erase m)).symm.trans (tests_insert _ _)
      rw [eq]
      exact insert_finite (tests_le _) u q
    · have e : tests s = ∅ := by
        ext X
        exact ⟨fun ⟨_,m,_⟩ ↦ (z ⟨_,m⟩).elim,fun e ↦ e.elim⟩
      rw [e]
      exact empty_finite fin W

theorem subfunctor_of_one_point (step : OnePointStep k) : SubfunctorStep k := by
  classical
  intro A _ _ _ C W t w _ fin fw nf
  have : Finite (IndecTypes W) := by
    apply Finite.of_not_infinite
    intro inf
    let e := Infinite.natEmbedding (IndecTypes W)
    exact fw ⟨fun i ↦ (e i).out.val,fun i ↦ (e i).out.property.1,fun i ↦ (e i).out.property.2,
      fun i j n v ↦ n (e.injective ((Quotient.out_eq _).symm.trans
        ((Quotient.sound v).trans (Quotient.out_eq _))))⟩
  let _ := Fintype.ofFinite (IndecTypes W)
  let s : Finset (IndecTypes W) := Finset.univ
  have r := tests_finite step t w fin nf s (fun _ _ _ _ ↦ Finset.mem_univ _)
  have know : ∀ R ∈ W, Indecomposable A R.V → ∃ S ∈ tests s, Nonempty (R.V ≃ₗ[A] S.V) := by
    intro R a b
    let i : IndecTypes W := Quotient.mk _ ⟨R,a,b⟩
    obtain ⟨e⟩ : Nonempty (i.out.val.V ≃ₗ[A] R.V) := Quotient.exact (Quotient.out_eq i)
    exact ⟨_,⟨i,Finset.mem_univ _,rfl⟩,⟨e.symm⟩⟩
  intro X m F a
  obtain ⟨i,j,n,e,l,q⟩ := r X m F (fun i ↦ ⟨(a i).1,fun u h ↦
    (a i).2 u (seen_all w know (tests_le s) h)⟩)
  exact ⟨i,j,n,e,seen_all w know (tests_le s) l,seen_all w know (tests_le s) q⟩

end Extension
end LiftingProblem.BT3.FinitePart

namespace LiftingProblem.BT3
open FinitePart.Extension
universe u

/-- Conditional on the one-point subspace problem over imperfect separably closed fields. -/
theorem general_of_subspace (k : Type u) [Field k]
    (step : ∀ (S : Type u) [Field S] [IsSepClosed S] [Infinite S],
      ¬ PerfectField S → OnePointStep S) : General k :=
  general_of_subfunctor k fun S _ _ _ n ↦ subfunctor_of_one_point (step S n)

end LiftingProblem.BT3
