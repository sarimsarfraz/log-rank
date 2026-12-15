module

public import LogRank.ScaleTransfer.Descent

/-!
# A finite family of possible common projection words

The alphabet contains a no-op, a move toward the data, and one
gradient move for each observation, including the ordinary norm.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {G : Type} [Fintype G] {Y : Gauge G} {A : Mat G} {x z z' : G → ℝ}
  {M a σ : ℝ} {n : ℕ}

abbrev Letter (Y : Gauge G) := Option (Option (Option Y.J))
abbrev Word (Y : Gauge G) (n : ℕ) := Fin n → Letter Y

def advance (Y : Gauge G) (a : ℝ) (A : Mat G) : Letter Y → Mat G
  | none => A
  | some none => (1-a) • A + a • (1 : Mat G)
  | some (some j) => ((1 : Mat G) - a • ((observe Y j)ᵀ * observe Y j)) * A

def run (Y : Gauge G) (a : ℝ) : ∀ {n : ℕ}, Word Y n → Mat G
  | 0, _ => 0
  | n+1, w => advance Y a (run Y a (n := n) (Fin.tail w)) (w 0)

lemma run_cons (Y : Gauge G) (a : ℝ) (w : Word Y n) (b : Letter Y) :
    run Y a (Fin.cons b w) = advance Y a (run Y a w) b := by
  simp only [run,Fin.tail_cons,Fin.cons_zero]

lemma advance_apply (Y : Gauge G) (a : ℝ) (A : Mat G) (x : G → ℝ) :
    advance Y a A (some none) *ᵥ x = (A *ᵥ x) + a • (x - A *ᵥ x) := by
  rw [advance,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  module

lemma advance_small (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (ha : Small A) (b : Letter Y) : Small (advance Y a A b) := by
  match b with
  | none => exact ha
  | some none =>
    intro x
    rw [← vnorm_sq,← vnorm_sq,advance,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    refine pow_le_pow_left₀ (vnorm_nn _) ((vnorm_add _ _).trans ?_) _
    rw [vnorm_scale,vnorm_scale,abs_of_nonneg (sub_nonneg.mpr h.small),abs_of_pos h.step]
    have hh : vnorm (A *ᵥ x) ≤ vnorm x := sqrt_le_sqrt (ha x)
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.small)]
  | some (some j) =>
    exact (gram_contract h.step h.pos.le h.gram (observed_bound h.unit hY j)).comp ha

lemma run_small (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (w : Word Y n) : Small (run Y a w) := by
  induction n with
  | zero =>
    intro x
    rw [run,zero_mulVec,zero_dotProduct]
    exact dot_nn _
  | succ n ih => rw [run]; exact advance_small h hY (ih _) _

def distSq (Y : Gauge G) (A : Mat G) (z : G → ℝ) :=
  vnorm (A *ᵥ z - project Y z)^2

lemma distSq_nn (Y : Gauge G) (A : Mat G) (z : G → ℝ) : 0 ≤ distSq Y A z :=
  sq_nonneg _

lemma distSq_zero (Y : Gauge G) (z : G → ℝ) : distSq Y 0 z ≤ 1 := by
  rw [distSq,zero_mulVec,vnorm_sub_sq,zero_dotProduct,vnorm_zero]
  linarith only [pow_le_pow_left₀ (vnorm_nn _) (project_adm Y z).1 2]

def over (Y : Gauge G) (A : Mat G) (z : G → ℝ) (j : Option Y.J) :=
  vnorm (observe Y j *ᵥ (A *ᵥ z))^2

lemma distSq_decrease (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hA : Small A) (hz : vnorm z ≤ M)
    (j : Option Y.J) (hf : 1+σ ≤ over Y A z j) :
    distSq Y (advance Y a A (some (some j))) z ≤ distSq Y A z - a*σ/2 := by
  rw [distSq,advance,← mulVec_mulVec,sub_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec]
  exact gram_descend h (observed_bound h.unit hY j) ((sqrt_le_sqrt (hA z)).trans hz)
    ((observed_value _ _ _).trans (adm_iff.mp (project_adm Y z))) hf

lemma distSq_near (h : StepFit M a σ)
    (hA : Small A) (hz : vnorm z ≤ M)
    (hf : ∀ j, over Y A z j ≤ 1+2*σ) :
    distSq Y (advance Y a A (some none)) z ≤
      distSq Y A z - 2*a*distSq Y A z + 9*a*σ*M := by
  rw [distSq,advance_apply]
  have hi : 1 ≤ 1+2*σ := by linarith only [h.tol]
  apply near_descend h hz ((sqrt_le_sqrt (hA z)).trans hz)
  apply value_le
  intro j
  exact le_of_sq_le_sq ((hf j).trans (le_self_pow₀ hi (by decide))) (zero_le_one.trans hi)

lemma advance_both (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hA : Small A) (hz : vnorm z ≤ M) (hz' : vnorm z' ≤ M)
    (hc : ∀ j, |over Y A z j - over Y A z' j| ≤ σ)
    (hd : 20*σ*M < distSq Y A z + distSq Y A z') :
    ∃ b, distSq Y (advance Y a A b) z + distSq Y (advance Y a A b) z' ≤
      distSq Y A z + distSq Y A z' - a*σ := by
  by_cases hv : ∃ j, 1+σ ≤ over Y A z j ∧ 1+σ ≤ over Y A z' j
  · obtain ⟨j,h₁,h₂⟩ := hv
    refine ⟨some (some j),?_⟩
    linarith only [distSq_decrease h hY hA hz j h₁, distSq_decrease h hY hA hz' j h₂]
  have hi (j) : over Y A z j ≤ 1+2*σ ∧ over Y A z' j ≤ 1+2*σ := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hc j)
    have hj := not_and_or.mp (not_exists.mp hv j)
    rcases hj with h'|h' <;> constructor <;> linarith only [h₁,h₂,h',h.tol]
  refine ⟨some none,?_⟩
  linarith only [distSq_near h hA hz (fun j => (hi j).1),
    distSq_near h hA hz' (fun j => (hi j).2),mul_lt_mul_of_pos_left hd h.step,
    mul_le_mul_of_nonneg_left h.unit (mul_pos h.step h.tol).le,mul_pos h.step h.tol]



lemma word_aux (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hz : vnorm z ≤ M) (hz' : vnorm z' ≤ M)
    (hc : ∀ (w : Word Y n) j, |over Y (run Y a w) z j - over Y (run Y a w) z' j| ≤ σ) :
    ∃ w : Word Y n, distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 20*σ*M ∨
      distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 2-n*(a*σ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => none,Or.inr ?_⟩
    simp only [run,Nat.cast_zero,zero_mul,sub_zero]
    linarith only [distSq_zero Y z,distSq_zero Y z']
  | succ n ih =>
    have hm (w : Word Y n) : run Y a (Fin.cons none w) = run Y a w := by
      rw [run_cons,advance]
    have he (w : Word Y n) (j) :
        |over Y (run Y a w) z j - over Y (run Y a w) z' j| ≤ σ := by
      simpa only [hm] using hc (Fin.cons none w) j
    obtain ⟨w,hw⟩ := ih he
    by_cases hd : distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 20*σ*M
    · exact ⟨Fin.cons none w,Or.inl (by rwa [hm])⟩
    obtain ⟨b,hb⟩ := advance_both h hY (run_small h hY w) hz hz' (he w) (lt_of_not_ge hd)
    refine ⟨Fin.cons b w,Or.inr ?_⟩
    rw [run_cons,Nat.cast_succ]
    linarith only [hb,hw.resolve_left hd]

theorem common_word (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hz : vnorm z ≤ M) (hz' : vnorm z' ≤ M)
    (hn : 2 < (n:ℝ)*(a*σ))
    (hc : ∀ (w : Word Y n) j, |over Y (run Y a w) z j - over Y (run Y a w) z' j| ≤ σ) :
    ∃ w : Word Y n, distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 20*σ*M := by
  obtain ⟨w,hw⟩ := word_aux h hY hz hz' hc
  exact ⟨w,hw.resolve_right fun hi => (sub_neg.mpr hn).not_ge
    ((add_nonneg (distSq_nn _ _ _) (distSq_nn _ _ _)).trans hi)⟩

end LogRank.ScaleTransfer.Coord
