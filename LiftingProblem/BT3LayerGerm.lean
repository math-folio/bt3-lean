module

public import LiftingProblem.BT3Layer

/-! # The representation at the generic point of an infinite layer -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module Matrix TensorProduct
universe u
variable {k S A n m J r : Type u} [Field k] [Field S] [Algebra k S]
  [Ring A] [Algebra k A] [Fintype n] [DecidableEq n] [Fintype J]
  {α : Type*} (l : Filter α)

def mat (D : α → Matrix n m S) : Matrix n m (Germ l S) :=
  Matrix.of fun i j ↦ Germ.ofFun fun a ↦ D a i j

omit [Fintype n] [DecidableEq n] [Field S] in
theorem mat_eq {D F : α → Matrix n m S} [Finite n] [Finite m] :
    mat l D = mat l F ↔ ∀ᶠ a in l, D a = F a :=
  ⟨fun h ↦ (eventually_all.mpr (fun i ↦ eventually_all.mpr fun j ↦
    (Germ.coe_eq (l := l) (f := fun a ↦ D a i j) (g := fun a ↦ F a i j)).mp
      (congrArg (fun T : Matrix n m _ ↦ T i j) h))).mono fun _ e ↦ Matrix.ext e,
    fun h ↦ Matrix.ext fun i j ↦ Germ.coe_eq.mpr (h.mono fun _ e ↦
      congrArg (fun T : Matrix n m _ ↦ T i j) e)⟩

omit [Fintype n] [DecidableEq n] [Field S] in
theorem rep_mat (P : Matrix n m (Germ l S)) : ∃ D, mat l D = P :=
  let v := fun i j ↦ (represents (P i j)).choose
  ⟨fun a ↦ Matrix.of fun i j ↦ v i j a,Matrix.ext fun i j ↦ (represents (P i j)).choose_spec⟩

omit [DecidableEq n] in
theorem mat_mul (D : α → Matrix m n S) (F : α → Matrix n r S) :
    mat l (fun a ↦ D a * F a) = mat l D * mat l F :=
  Matrix.ext fun i j ↦
    have h := map_sum (Germ.coeRingHom l : (α → S) →+* Germ l S)
      (fun t a ↦ D a i t * F a t j) Finset.univ
    (congrArg (Germ.ofFun (l := l)) (_root_.funext fun a ↦
      (Matrix.mul_apply (M := D a) (N := F a) (i := i) (k := j)).trans
        (Finset.sum_apply a Finset.univ (fun t a ↦ D a i t * F a t j)).symm)).trans h

omit [Fintype n] in
theorem mat_one : mat l (fun _ ↦ (1 : Matrix n n S)) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [mat,Matrix.one_apply,h] <;> rfl

def family (M : α → A →ₐ[k] Matrix n n S) : A →ₐ[k] Matrix n n (Germ l S) where
  toFun a := mat l (fun j ↦ M j a)
  map_zero' := Matrix.ext fun i j ↦
    Germ.coe_eq.mpr (Eventually.of_forall fun a ↦ congrArg (fun N : Matrix n n S ↦ N i j)
      (map_zero (M a)))
  map_one' := (mat_eq l |>.mpr (Eventually.of_forall (fun j ↦ map_one (M j)))).trans (mat_one l)
  map_add' a b := Matrix.ext fun i j ↦ Germ.coe_eq.mpr (Eventually.of_forall fun r ↦
    congrArg (fun N : Matrix n n S ↦ N i j) (map_add (M r) a b))
  map_mul' a b := ((mat_eq l).mpr (Eventually.of_forall fun j ↦ map_mul (M j) a b)).trans
    (mat_mul l _ _)
  commutes' c := by
    change mat l _ = _
    rw [(mat_eq l (D := fun j ↦ M j (algebraMap k A c))
      (F := fun _ ↦ algebraMap k (Matrix n n S) c)).mpr (Eventually.of_forall fun j ↦ (M j).commutes c)]
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    exact (congrArg (c • ·) (mat_one (S := S) (n := n) l))

variable {β : Type} {U : Ultrafilter β}

theorem retract_ev [Fintype m] {U : Ultrafilter β} {M : β → J → Matrix n n S} {N : β → J → Matrix m m S}
    (h : retract (fun j ↦ mat U.toFilter (fun a ↦ M a j)) (fun j ↦ mat U.toFilter (fun a ↦ N a j))) :
    ∀ᶠ a in U.toFilter, retract (M a) (N a) := by
  let l := U.toFilter
  obtain ⟨P,Q,e,p,q⟩ := h
  obtain ⟨D,rfl⟩ := rep_mat l P
  obtain ⟨F,rfl⟩ := rep_mat l Q
  have inv : ∀ᶠ a in l, F a * D a = 1 :=
    (mat_eq l).mp ((mat_mul l F D).trans (e.trans (mat_one l).symm))
  have left : ∀ᶠ a in l, ∀ j, D a * M a j = N a j * D a :=
    eventually_all.mpr fun j ↦ (mat_eq l).mp ((mat_mul l _ _).trans
      ((p j).trans (mat_mul l _ _).symm))
  have right : ∀ᶠ a in l, ∀ j, F a * N a j = M a j * F a :=
    eventually_all.mpr fun j ↦ (mat_eq l).mp ((mat_mul l _ _).trans
      ((q j).trans (mat_mul l _ _).symm))
  exact (inv.and (left.and right)).mono fun a ha ↦ ⟨D a,F a,ha⟩

def Escapes (k : Type u) [Field k] [Algebra k S] (D : J → Matrix n n S) : Prop :=
  ∀ (m : Type u) [Fintype m] (C : J → Matrix m m k),
    ¬ retract D (fun a ↦ (C a).map (algebraMap k S))

theorem family_escapes (b : Basis J k A) (M : ℕ → A →ₐ[k] Matrix n n S)
    (fin : ∀ (m : Type u) [Fintype m] (N : J → Matrix m m S),
      Set.Finite {i | retract (fun a ↦ M i (b a)) N}) :
    Escapes k (fun j ↦ family (hyperfilter ℕ).toFilter M (b j)) := by
  intro m fm C h
  let N := fun a ↦ (C a).map (algebraMap k S)
  let U := hyperfilter ℕ
  have eq (a : J) : mat U.toFilter (fun _ ↦ N a) =
      (C a).map (algebraMap k (Germ U.toFilter S)) :=
    Matrix.ext fun i j ↦ (germs k U.toFilter S).commutes (C a i j)
  have ev : ∀ᶠ i in U.toFilter, retract (fun a ↦ M i (b a)) N :=
    retract_ev (U := U) (M := fun i a ↦ M i (b a)) (N := fun _ ↦ N)
      (by simp only [eq]; exact h)
  exact (ev.and (show ∀ᶠ i in U.toFilter, ¬ retract (fun a ↦ M i (b a)) N from
    hyperfilter_le_cofinite (fin m N).compl_mem_cofinite)).exists.elim fun _ e ↦ e.2 e.1

omit [Fintype J] in
theorem retract_map [Fintype m] {L : Type u} [Field L] (f : S →+* L)
    {D : J → Matrix n n S} {C : J → Matrix m m S} (h : retract D C) :
    retract (fun i ↦ (D i).map f) (fun i ↦ (C i).map f) :=
  let ⟨P,Q,inv,hp,hq⟩ := h
  ⟨P.map f,Q.map f,by rw [← Matrix.map_mul,inv,Matrix.map_one _ (map_zero f) (map_one f)],
    fun j ↦ by rw [← Matrix.map_mul,hp,Matrix.map_mul],
    fun j ↦ by rw [← Matrix.map_mul,hq,Matrix.map_mul]⟩

/-- Generic finite representation. No representation obtained by extending
a finite k-module contains this one as a direct summand. -/
theorem generic_point [Module.Finite k A] [Algebra.IsSeparable k S]
    (b : Basis J k A) (h : InfiniteLayer S (S ⊗[k] A)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Algebra.EssFiniteType k L)
      (_ : Algebra.IsSeparablyGenerated k L) (n : Type u) (_ : Fintype n)
      (_ : DecidableEq n) (D : A →ₐ[k] Matrix n n L), Escapes k (fun j ↦ D (b j)) := by
  obtain ⟨n,fn,dn,M,fin⟩ := layer_matrices b h
  let U := hyperfilter ℕ
  let T := Germ U.toFilter S
  let μ := family U.toFilter M
  let s := Set.range (fun z : J × n × n ↦ μ (b z.1) z.2.1 z.2.2)
  let L := IntermediateField.adjoin k s
  have fg : Algebra.EssFiniteType k L :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  have sep := (geometrically_separable k S U).forall_isSeparablyGenerated L fg
  obtain ⟨D,hD⟩ := Block.descend μ b L.toSubalgebra (fun j i l ↦
    IntermediateField.subset_adjoin k s (show μ (b j) i l ∈ s from ⟨(j,i,l),rfl⟩))
  refine ⟨L,_,_,fg,sep,n,fn,dn,D,fun m _ C hr ↦ family_escapes b M fin m C ?_⟩
  have hm := retract_map L.val.toRingHom hr
  have left : (fun a ↦ (D (b a)).map L.val.toRingHom) = (fun a ↦ μ (b a)) :=
    _root_.funext fun a ↦ Matrix.ext fun i j ↦ hD (b a) i j
  have right : (fun a ↦ ((C a).map (algebraMap k L)).map L.val.toRingHom) =
      fun a ↦ (C a).map (algebraMap k T) :=
    _root_.funext fun a ↦ Matrix.ext fun i j ↦ L.val.commutes (C a i j)
  rw [left,right] at hm
  exact hm

end LiftingProblem.BT3.Parameter
