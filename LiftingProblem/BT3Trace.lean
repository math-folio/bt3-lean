module

public import LiftingProblem.BT3LayerGerm
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # H. Separability splits the generic module after restriction of scalars -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Module LinearMap Matrix Algebra TensorProduct
universe u
variable {k T L A n m J I : Type u} [Field k] [Field T] [Field L] [Algebra k T]
  [Algebra T L] [Algebra k L] [IsScalarTower k T L] [Ring A] [Algebra k A]
  [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] (b : Basis I T L)

section
variable [Module.Finite T L] [Algebra.IsSeparable T L]

theorem entries (x : L) (i j : I) :
    leftMulMatrix b x i j = Algebra.trace T L (x * b j * b.traceDual i) :=
  (leftMulMatrix_eq_repr_mul b x i j).trans
    (by simpa only [Basis.traceDual_traceDual,traceForm_apply] using
      (b.traceDual.traceDual_repr_apply (x * b j) i))

theorem dual_sum : ∑ i, b i * b.traceDual i = 1 :=
  (LinearMap.ker_eq_bot.mp (BilinForm.nondegenerate_iff_ker_eq_bot.mp
    (traceForm_nondegenerate T L))) (LinearMap.ext fun x ↦ by
      rw [traceForm_apply,traceForm_apply,one_mul,mul_comm,Finset.mul_sum,map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_assoc]; exact (entries b x i i).symm).trans (trace_eq_matrix_trace b x).symm)

theorem dual_action (x : L) (i : I) :
    ∑ j, algebraMap T L (leftMulMatrix b x i j) * b.traceDual j = b.traceDual i * x :=
  (Finset.sum_congr rfl fun j _ ↦
    show _ = (b.traceDual.repr (b.traceDual i * x)) j • b.traceDual j from by
      rw [Basis.traceDual_repr_apply,traceForm_apply,entries,Algebra.smul_def,
        mul_assoc (b.traceDual i) x (b j),mul_comm (b.traceDual i)]).trans
    (b.traceDual.sum_repr _)

end

theorem regular_action (x : L) (j : I) :
    ∑ i, b i * algebraMap T L (leftMulMatrix b x i j) = x * b j :=
  (Finset.sum_congr rfl fun i _ ↦
    show _ = b.repr (x * b j) i • b i from by
      rw [leftMulMatrix_eq_repr_mul,Algebra.smul_def,mul_comm]).trans (b.sum_repr _)

def blocks (M : Matrix n n L) : Matrix (n × I) (n × I) T :=
  Matrix.of fun z w ↦ leftMulMatrix b (M z.1 w.1) z.2 w.2

def restrict (M : A →ₐ[k] Matrix n n L) : A →ₐ[k] Matrix (n × I) (n × I) T :=
  ((((Matrix.compAlgEquiv n I T T).toAlgHom.comp
    (leftMulMatrix b).mapMatrix).restrictScalars k).comp M)

theorem split_regular [Module.Finite T L] [Algebra.IsSeparable T L]
    (D : J → Matrix n n L) :
    retract D (fun a ↦ (blocks b (D a)).map (algebraMap T L)) :=
  let P := Matrix.of fun z : n × I ↦ fun i : n ↦ if z.1 = i then b.traceDual z.2 else 0
  let Q := Matrix.of fun i : n ↦ fun z : n × I ↦ if i = z.1 then b z.2 else 0
  ⟨P,Q,Matrix.ext fun i j ↦ by
    by_cases h : i = j <;> simp [P,Q,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,h,ite_mul,mul_ite,dual_sum],
    fun a ↦ Matrix.ext fun i j ↦ by
      simp only [P,blocks,Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,Fintype.sum_prod_type,
        ite_mul,mul_ite,zero_mul,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true,dual_action],
    fun a ↦ Matrix.ext fun i j ↦ by
      simp only [Q,blocks,Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,Fintype.sum_prod_type,
        ite_mul,mul_ite,zero_mul,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true,regular_action]⟩

theorem retract.trans [Fintype m] [DecidableEq m] {r : Type u} [Fintype r]
    {D : J → Matrix n n L} {C : J → Matrix m m L} {B : J → Matrix r r L}
    (h : retract D C) (g : retract C B) : retract D B :=
  let ⟨P,Q,e,p,q⟩ := h
  let ⟨V,W,f,v,w⟩ := g
  ⟨V*P,Q*W,by rw [Matrix.mul_assoc,← Matrix.mul_assoc W,f,Matrix.one_mul,e],
    fun j ↦ by rw [Matrix.mul_assoc,p,← Matrix.mul_assoc,v,Matrix.mul_assoc],
    fun j ↦ by rw [Matrix.mul_assoc,w,← Matrix.mul_assoc,q,Matrix.mul_assoc]⟩

omit [Algebra T L] [IsScalarTower k T L] in
theorem Escapes.descend {D : J → Matrix n n T} (f : T →ₐ[k] L)
    (h : Escapes k (fun i ↦ (D i).map f)) : Escapes k D :=
  fun m _ C hr ↦
    have e : (fun i ↦ ((C i).map (algebraMap k T)).map f.toRingHom) =
        (fun i ↦ (C i).map (algebraMap k L)) :=
      _root_.funext fun _ ↦ Matrix.ext fun _ _ ↦ f.commutes _
    h m C (e ▸ retract_map f.toRingHom hr)

theorem escapes_restrict [Module.Finite T L] [Algebra.IsSeparable T L]
    {D : J → Matrix n n L} (h : Escapes k D) :
    Escapes k (fun j ↦ blocks b (D j)) :=
  Escapes.descend (IsScalarTower.toAlgHom k T L) fun m _ C hr ↦
    h m C ((split_regular b D).trans hr)

abbrev RationalField (k σ : Type u) [Field k] := FractionRing (MvPolynomial σ k)

variable {S : Type u} [Field S] [Algebra k S] [Algebra.IsSeparable k S] [Fintype J]

theorem rational_family [Module.Finite k A] (a : Basis J k A)
    (h : InfiniteLayer S (S ⊗[k] A)) :
    ∃ (σ n : Type u) (_ : Fintype n) (_ : DecidableEq n)
      (D : A →ₐ[k] Matrix n n (RationalField k σ)), Escapes k (fun i ↦ D (a i)) := by
  classical
  obtain ⟨F,_,_,_,sep,n,fn,dn,M,hM⟩ := generic_point a h
  obtain ⟨s,hs,hsep⟩ := sep.isSeparable
  let x : s → F := Subtype.val
  let T := IntermediateField.adjoin k (Set.range x)
  have : Algebra.IsSeparable T F := by
    rw [show T = IntermediateField.adjoin k s from congrArg (IntermediateField.adjoin k) (Subtype.range_coe (s := s))]
    exact hsep
  have : EssFiniteType T F := EssFiniteType.of_comp k T F
  have : Module.Finite T F := finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Free.chooseBasis T F
  let e := hs.1.aevalEquivField
  let V := restrict b M
  refine ⟨s,n × Module.Free.ChooseBasisIndex T F,_,_,e.symm.toAlgHom.mapMatrix.comp V,
    Escapes.descend e.toAlgHom ?_⟩
  have eq : (fun i ↦ ((e.symm.toAlgHom.mapMatrix.comp V) (a i)).map e.toAlgHom) =
      (fun i ↦ blocks b (M (a i))) :=
    _root_.funext fun _ ↦ Matrix.ext fun _ _ ↦ e.apply_symm_apply _
  rw [eq]
  exact escapes_restrict b hM

end LiftingProblem.BT3.Parameter
