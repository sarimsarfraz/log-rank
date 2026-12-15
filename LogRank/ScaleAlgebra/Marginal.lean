module

public import LogRank.ScaleAlgebra.Expansion
public import LogRank.ScaleAlgebra.Root

/-!
# Consistency of the marginals of a full density matrix
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J A W : Type}

lemma ptr_pd [Fintype I] [Nonempty I] {X : Mat (I × J)} (h : X.PosDef) :
    (ptr X).PosDef := by
  rw [ptr_eq_sum]
  exact posDef_sum univ_nonempty fun _ _ => h.submatrix (fun _ _ he => congrArg Prod.snd he)

lemma ptr_kron [Fintype I] (X : Mat I) (Y : Mat J) :
    ptr (X ⊗ₖ Y) = X.trace • Y := by
  ext i j
  simp only [ptr,Matrix.of_apply,kron_entry,trace,diag_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul]

lemma turn_kron (X : Mat I) (Y : Mat J) : turn (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext i j
  exact mul_comm _ _

lemma turn_pull {K L : Type} (e : K ≃ I) (f : L ≃ J) (X : Mat (I × J)) :
    turn (pull (e.prodCongr f) X) = pull (f.prodCongr e) (turn X) := rfl

lemma ip_ext [Fintype I] [Fintype J] {X Y : Matrix I J ℝ}
    (h : ∀ Z, ip Z X = ip Z Y) : X = Y := by
  have ht : ip (X-Y) (X-Y) = 0 := by
    rw [ip,Matrix.mul_sub,trace_sub,sub_eq_zero]
    exact h _
  rw [fnorm_ip_self,sq_eq_zero_iff,fnorm_zero] at ht
  exact sub_eq_zero.mp ht

lemma ptr_pull_ip {K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (e : K ≃ I × J) (X : Mat J) (Z : Mat K) :
    ip X (ptr (pull e.symm Z)) = ip Z (pull e ((1 : Mat I) ⊗ₖ X)) := by
  rw [← probe_one_left,probe,← ip_via e e,pull,via_cancel']
  rfl

variable [Fintype A] [DecidableEq A] {S E L U : Finset A}

/-- Extend an operator from a subset of slots by the identity elsewhere. -/
def extendOp [Fintype W] [DecidableEq W] (S : Finset A) (X : Mat (Words W S)) :
    Mat (A → W) := pull (cutWords W S) (X ⊗ₖ 1)

variable [Fintype W]

/-- The full density traced down to the slots in S. -/
def marginal (S : Finset A) (Z : Mat (A → W)) : Mat (Words W S) :=
  ptr (turn (pull (cutWords W S).symm Z))

omit [Fintype A] [DecidableEq A] [Fintype W] in
lemma words_nonempty [Nonempty (A → W)] (S : Finset A) : Nonempty (Words W S) :=
  Nonempty.map (portionOf S) (inferInstance : Nonempty (A → W))

attribute [local instance] words_nonempty

lemma marginal_pd [Nonempty (A → W)] (S : Finset A) {Z : Mat (A → W)} (hz : Z.PosDef) :
    (marginal S Z).PosDef :=
  ptr_pd ((pull_pd _ hz).submatrix (Equiv.prodComm _ _).injective)

lemma marginal_trace (S : Finset A) (Z : Mat (A → W)) : (marginal S Z).trace = Z.trace := by
  rw [marginal,trace_ptr,show turn (pull (cutWords W S).symm Z) =
    pull (Equiv.prodComm _ _) (pull (cutWords W S).symm Z) by rfl,trace_pull,trace_pull]

lemma marginal_dom (S : Finset A) {Z Z' : Mat (A → W)} (h : Dom Z Z') :
    Dom (marginal S Z) (marginal S Z') := by
  intro v
  rw [marginal,marginal,quad_ptr,quad_ptr]
  exact sum_le_sum fun i _ =>
    dom_pull (Equiv.prodComm _ _) (dom_pull (cutWords W S).symm h) _

lemma marginal_tensor (S : Finset A) (X : Mat (Words W S)) (Y : Mat (Words W Sᶜ)) :
    marginal S (pull (cutWords W S) (X ⊗ₖ Y)) = Y.trace • X := by
  rw [marginal,pull_cancel,turn_kron,ptr_kron]

lemma marginal_scale (S : Finset A) (t : ℝ) (Z : Mat (A → W)) :
    marginal S (t • Z) = t • marginal S Z := by
  ext
  simp only [marginal,ptr,Matrix.of_apply,turn,Matrix.submatrix_apply,pull_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

omit [Fintype W] in
lemma Division.split_complement (h : Division E L U) :
    Division Uᶜ L Eᶜ := by
  refine ⟨Disjoint.mono_left h.left disjoint_compl_right,?_⟩
  ext i
  rw [mem_union,mem_compl,mem_compl,← h.join,mem_union]
  have hh : i ∈ L → i ∉ U := fun h' => Finset.disjoint_left.mp h.disj h'
  tauto

omit [Fintype A] [Fintype W] in
lemma portion_eq (h : Division E L U) (x y : A → W) :
    portionOf E x = portionOf E y ↔
      portionOf L x = portionOf L y ∧ portionOf U x = portionOf U y := by
  rw [← (h.words W).injective.eq_iff,Division.words_apply,Division.words_apply,
    trim_portion,trim_portion,trim_portion,trim_portion,Prod.mk.injEq]

variable [DecidableEq W]

lemma extendOp_combine (h : Division E L U) (X : Mat (Words W U)) :
    extendOp E (h.combine 1 X) = extendOp U X := by
  ext x y
  change ((1 : Mat (Words W L)) (portionOf L x) (portionOf L y) *
      X (portionOf U x) (portionOf U y)) *
       (1 : Mat (Words W Eᶜ)) (portionOf Eᶜ x) (portionOf Eᶜ y) =
    X (portionOf U x) (portionOf U y) *
      (1 : Mat (Words W Uᶜ)) (portionOf Uᶜ x) (portionOf Uᶜ y)
  simp only [Matrix.one_apply,portion_eq h.split_complement x y]
  by_cases h₁ : portionOf L x = portionOf L y <;>
    by_cases h₂ : portionOf Eᶜ x = portionOf Eᶜ y <;> simp [h₁,h₂]

lemma marginal_ip (S : Finset A) (X : Mat (Words W S)) (Z : Mat (A → W)) :
    ip X (marginal S Z) = ip Z (extendOp S X) := by
  rw [marginal,← probe_one,probe,← ip_via (cutWords W S) (cutWords W S),extendOp,pull]
  rw [via_cancel']
  rfl

omit [DecidableEq W] in
lemma marginal_right (h : Division E L U) (Z : Mat (A → W)) :
    ptr (pull (h.words W).symm (marginal E Z)) = marginal U Z := by
  apply ip_ext
  intro X
  rw [ptr_pull_ip,marginal_ip,← extendOp_combine h,← marginal_ip,ip_comm]
  rfl

omit [DecidableEq W] in
lemma marginal_left (h : Division E L U) (Z : Mat (A → W)) :
    ptr (turn (pull (h.words W).symm (marginal E Z))) = marginal L Z := by
  have he : (Equiv.prodComm _ _).trans (h.words W).symm = (h.symm.words W).symm := by
    apply Equiv.symm_bijective.injective
    exact Equiv.ext fun _ => rfl
  change ptr (pull (Equiv.prodComm _ _) (pull (h.words W).symm _)) = _
  rw [pull_comp,he,marginal_right]

end LogRank.ScaleAlgebra
