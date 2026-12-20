module
public import LiftingProblem.BT3Torsion

/-! # A2. The first cover and its simple object -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}

def InfiniteType (D : Set (Obj k A)) : Prop :=
  ∃ X : ℕ → Obj k A, (∀ i, X i ∈ D) ∧ (∀ i, Indecomposable A (X i).V) ∧
    ∀ i j, i ≠ j → ¬ Nonempty ((X i).V ≃ₗ[A] (X j).V)

structure First (C D : Set (Obj k A)) : Prop where
  c : Torsion C
  d : Torsion D
  le : C ⊆ D
  fin : ¬ InfiniteType C
  inf : InfiniteType D
  cover : ∀ E : Set (Obj k A), Torsion E → C ⊆ E → E ⊆ D → ¬ E ⊆ C → D ⊆ E

theorem first_cover (b : BrickFinite k A) (inf : RepInfinite k A) :
    ∃ C D : Set (Obj k A), First C D := by
  let p := {T : Set (Obj k A) | Torsion T ∧ InfiniteType T}
  have all : Set.univ ∈ p := by
    obtain ⟨V,a,m,l,t,f,h,g⟩ := inf
    exact ⟨⟨fun _ _ ↦ trivial,fun _ _ _ ↦ trivial,fun _ _ _ _ ↦ trivial⟩,
      fun i ↦ {V := V i},fun _ ↦ trivial,h,g⟩
  have fp : p.Finite := (torsion_finite b).subset fun _ h ↦ h.1
  obtain ⟨D,⟨d,i⟩,minD⟩ := fp.exists_minimal ⟨_,all⟩
  let q := {T : Set (Obj k A) | Torsion T ∧ T ⊆ D ∧ ¬ InfiniteType T}
  have bot : {X : Obj k A | Subsingleton X.V} ∈ q := by
    refine ⟨⟨fun _ h ↦ h,?_,?_⟩,fun X h ↦ d.zero X h,?_⟩
    · intro X Y f sur h
      have : Subsingleton X.V := h
      exact sur.subsingleton
    · intro X U s t
      have e := X.dim_quot U
      have a : (X.sub U).dim = 0 := finrank_zero_iff.mpr s
      have g : (X.quot U).dim = 0 := finrank_zero_iff.mpr t
      exact (finrank_zero_iff (R := k) (M := X.V)).mp (show X.dim = 0 by omega)
    · rintro ⟨X,h,t,_⟩
      exact (not_subsingleton_iff_nontrivial.mpr (t 0).1) (h 0)
  have fq : q.Finite := (torsion_finite b).subset fun _ h ↦ h.1
  obtain ⟨C,⟨c,l,n⟩,maxC⟩ := fq.exists_maximal ⟨_,bot⟩
  refine ⟨C,D,c,d,l,n,i,fun E e le lt ne ↦ minD ⟨e,?_⟩ lt⟩
  exact Classical.byContradiction fun no ↦ ne (maxC ⟨e,lt,no⟩ le)

def Orth (C : Set (Obj k A)) (Y : Obj k A) : Prop :=
  ∀ X ∈ C, ∀ f : X.V →ₗ[A] Y.V, f = 0

def Wall (C D : Set (Obj k A)) := {X ∈ D | Orth C X}

theorem First.label (h : First C D) : ∃ S, LeastDiff D C S := by
  apply least_diff
  intro le
  obtain ⟨X,m,i,n⟩ := h.inf
  exact h.fin ⟨X,fun j ↦ le (m j),i,n⟩

theorem First.orth (h : First C D) (s : LeastDiff D C S) : Orth C S := by
  intro X m f
  by_contra n
  exact s.out (h.c.quotient f (s.epi h.d h.c (h.le m) f n) m)

def NoMap (S : Obj k A) := {X : Obj k A | ∀ f : X.V →ₗ[A] S.V, f = 0}

theorem noMap_torsion (S : Obj k A) : Torsion (NoMap S) := by
  constructor
  · intro X a f
    exact Subsingleton.elim _ _
  · intro X Y f sur m g
    exact LinearMap.ext fun y ↦ by
      obtain ⟨x,rfl⟩ := sur y
      exact DFunLike.congr_fun (m (g.comp f)) x
  · intro X U a b f
    have le : U ≤ ker f := fun x hx ↦ mem_ker.mpr (DFunLike.congr_fun (a (f.comp U.subtype)) (⟨x,hx⟩ : U))
    exact LinearMap.ext fun x ↦ DFunLike.congr_fun (b (U.liftQ f le)) (U.mkQ x)

theorem Torsion.inter (c : Torsion C) (d : Torsion D) : Torsion (C ∩ D) :=
  ⟨fun X h ↦ ⟨c.zero X h,d.zero X h⟩,fun f s m ↦
    ⟨c.quotient f s m.1,d.quotient f s m.2⟩,fun X U a b ↦
    ⟨c.ext X U a.1 b.1,d.ext X U a.2 b.2⟩⟩

theorem First.detect (h : First C D) (s : LeastDiff D C S) (m : X ∈ D) :
    X ∈ C ↔ X ∈ NoMap S := by
  refine ⟨fun a ↦ h.orth s X a,fun a ↦ ?_⟩
  by_contra bad
  have inc : D ⊆ D ∩ NoMap S := h.cover _ (h.d.inter (noMap_torsion S))
    (fun Z z ↦ ⟨h.le z,h.orth s Z z⟩) Set.inter_subset_left (fun l ↦ bad (l ⟨m,a⟩))
  have : Nontrivial S.V := (s.brick h.d h.c).1
  obtain ⟨x,n⟩ := exists_ne (0 : S.V)
  exact n (DFunLike.congr_fun ((inc s.mem).2 LinearMap.id) x)

end LiftingProblem.BT3.FinitePart
