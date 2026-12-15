module
public import LogRank.ScaleModel.Series

/-! Partial operator bounds and their behavior under composition. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V J : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype J] {p q n : ℕ} {R D P S M : ℝ}

/-- Partial operator bounds. The binomial multiplicity is included in each coefficient. -/
def Caps (A : Coeff p U H Z) (u : U → ℝ) (P S : ℝ) : Prop :=
  ∀ i, i ≤ p → Op (jet A u i) (P*S^i)

variable {A B : Coeff p U H Z} {u : U → ℝ}

lemma Caps.value (h : Caps A u P S) : Op (atPower A u) P := by
  simpa only [pow_zero, mul_one, op_jet_zero_iff] using h 0 (Nat.zero_le _)

lemma Caps.nn (h : Caps A u P S) : 0 ≤ P := h.value.nn

lemma Caps.raw (h : Caps A u P S) : Op (canonical A) (P*S^p) :=
  (jet_top_eq A u) ▸ h _ le_rfl

lemma Caps.mono (h : Caps A u P S) (hP : P ≤ R) (hs : 0 ≤ S) (hS : S ≤ D) :
    Caps A u R D := by
  intro i hi
  exact (h i hi).mono (mul_le_mul hP (pow_le_pow_left₀ hs hS _)
    (pow_nonneg hs _) (h.nn.trans hP))

omit [Fintype Z] in
lemma jet_congr (h : ∀ v, atPower A v = atPower B v) (u : U → ℝ) (i : ℕ) :
    jet A u i = jet B u i := by
  simp only [jet, canonical_ext h]

lemma Caps.congr (h : Caps A u P S) (e : ∀ v, atPower A v = atPower B v) :
    Caps B u P S := fun i hi => jet_congr e _ i ▸ h i hi

lemma Caps.canonical (h : Caps A u P S) : Caps (ScaleModel.canonical A) u P S :=
  h.congr fun v => (canonical_power A v).symm

omit [Fintype Z] in
lemma jet_at_smul (A : Coeff p U H Z) (u v : U → ℝ) (c : ℝ) (hi : n ≤ p) :
    atPower (jet (c • A) u n) v = c • atPower (jet A u n) v := by
  refine jet_unique (g := fun i => c • atPower (jet A u i) v) ?_ hi
  intro t
  rw [atPower_coef_smul, atPower_line, Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

lemma Caps.smul (h : Caps A u P S) (a : ℝ) : Caps (a • A) u (|a| * P) S := by
  intro i hi
  rw [mul_assoc]
  exact jet_bound (((h i hi).rep.smul a).congr fun v => (jet_at_smul A u v a hi).symm)

lemma Caps.scale (h : Caps A u P S) (ha : 0 ≤ R) : Caps (R • A) u (R*P) S := by
  simpa only [abs_of_nonneg ha] using h.smul R

omit [Fintype Z] in
lemma jet_at_add (A B : Coeff p U H Z) (u v : U → ℝ) (hi : n ≤ p) :
    atPower (jet (A+B) u n) v = atPower (jet A u n) v + atPower (jet B u n) v := by
  refine jet_unique (g := fun i => atPower (jet A u i) v + atPower (jet B u i) v) ?_ hi
  intro t
  rw [atPower_add]
  simp only [atPower_line, smul_add, sum_add_distrib]

lemma Caps.add (h : Caps A u P S) (g : Caps B u D S) : Caps (A+B) u (P+D) S := by
  intro i hi
  rw [add_mul]
  exact jet_bound (((h i hi).rep.add (g i hi).rep).congr fun v => (jet_at_add A B u v hi).symm)

omit [Fintype Z] in
lemma jet_at_input (A : Coeff p U H Z) (C : Matrix H J ℝ) (u v : U → ℝ) (hi : n ≤ p) :
    atPower (jet (A * ((1 : Mat (Word U p)) ⊗ₖ C)) u n) v =
      atPower (jet A u n) v * C := by
  refine jet_unique (g := fun i => atPower (jet A u i) v * C) ?_ hi
  intro t
  rw [atPower_input]
  simp only [atPower_line, Matrix.sum_mul, Matrix.smul_mul]

lemma Caps.input (h : Caps A u P S) {C : Matrix H J ℝ} (hc : Op C D) :
    Caps (A * ((1 : Mat (Word U p)) ⊗ₖ C)) u (P*D) S := by
  intro i hi
  rw [mul_right_comm]
  exact jet_bound (((h i hi).rep.input hc).congr fun v => (jet_at_input A C u v hi).symm)

omit [Fintype V] in
lemma jet_at_output (A : Coeff p U H Z) (C : Matrix V Z ℝ) (u v : U → ℝ) (hi : n ≤ p) :
    atPower (jet (C*A) u n) v = C * atPower (jet A u n) v := by
  refine jet_unique (g := fun i => C * atPower (jet A u i) v) ?_ hi
  intro t
  rw [atPower_output]
  simp only [atPower_line, Matrix.mul_sum, Matrix.mul_smul]

lemma Caps.output (h : Caps A u P S) {C : Matrix V Z ℝ} (hc : Op C D) :
    Caps (C*A) u (D*P) S := by
  intro i hi
  rw [mul_assoc]
  exact jet_bound (((h i hi).rep.output hc).congr fun v => (jet_at_output A C u v hi).symm)

def pre (A : Coeff p U H Z) (C : Matrix U V ℝ) : Coeff p V H Z :=
  A * (tensorMap (fun _ : Fin p => C) ⊗ₖ (1 : Mat H))

omit [Fintype Z] in
lemma atPower_pre (A : Coeff p U H Z) (C : Matrix U V ℝ) (v : V → ℝ) :
    atPower (pre A C) v = atPower A (C *ᵥ v) := by
  rw [pre, atPower_transform, Matrix.mul_one]

omit [Fintype Z] in
lemma jet_at_pre (A : Coeff p U H Z) (C : Matrix U V ℝ) (u v : V → ℝ) (hi : n ≤ p) :
    atPower (jet (pre A C) u n) v = atPower (jet A (C *ᵥ u) n) (C *ᵥ v) := by
  refine jet_unique (g := fun i => atPower (jet A (C *ᵥ u) i) (C *ᵥ v)) ?_ hi
  intro t
  rw [atPower_pre, Matrix.mulVec_add, Matrix.mulVec_smul, atPower_line]

lemma Caps.pre {C : Matrix U V ℝ} {v : V → ℝ} (h : Caps A (C *ᵥ v) P S) (hc : Op C D) :
    Caps (ScaleModel.pre A C) v P (S*D) := by
  intro i hi
  rw [mul_pow, ← mul_assoc]
  exact jet_bound (((h i hi).rep.pre hc).congr fun w => (jet_at_pre A C v w hi).symm)


/-- Composition before any compression. The extra factor from the outer
coefficient is paid only if at least one input of the composed map is free. -/
def compose (A : Coeff p U H Z) (B : Coeff q U J H) (eq : p+q=n) : Coeff n U J Z :=
  pack (A * ((1 : Mat (Word U p)) ⊗ₖ B)) eq

omit [Fintype Z] in
lemma atPower_compose (A : Coeff p U H Z) (B : Coeff q U J H) (eq : p+q=n) (u : U → ℝ) :
    atPower (compose A B eq) u = atPower A u * atPower B u := by
  rw [compose, pack_power, atPower_input, atPower_output]

omit [Fintype Z] in
lemma compose_line (A : Coeff p U H Z) (B : Coeff q U J H) (eq : p+q=n)
    (u v : U → ℝ) (t : ℝ) :
    atPower (compose A B eq) (u + t • v) =
      ∑ ij ∈ range (p+1) ×ˢ range (q+1), t^(ij.1+ij.2) •
        (atPower (jet A u ij.1) v * atPower (jet B u ij.2) v) := by
  rw [atPower_compose, atPower_line, atPower_line, Finset.sum_product, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, pow_add, mul_comm (t ^ _) (t ^ _)]

lemma Caps.mul {B : Coeff q U J H} (ha : Caps A u P S) (hb : Caps B u D S) (hs : 0 ≤ S) (eq : p+q=n) :
    Caps (compose A B eq) u (((p:ℝ)+1)*(q+1)*(P*D)) S := by
  intro i hi
  have hnn := mul_nonneg (mul_nonneg ha.nn hb.nn) (pow_nonneg hs i)
  rw [mul_assoc (_*_) (P*D)]
  have hc : (((range (p+1) ×ˢ range (q+1)).card):ℝ) = (p+1:ℝ)*(q+1) := by simp
  rw [← hc]
  apply jet_estimate_count (s := range (p+1) ×ˢ range (q+1))
    (d := fun ij => ij.1 + ij.2)
    (F := fun ij v => atPower (jet A u ij.1) v * atPower (jet B u ij.2) v)
    (compose_line A B eq u) hi hnn
  rintro ⟨j,k⟩ hjk rfl
  simp only [mem_product,mem_range,Nat.lt_succ_iff] at hjk
  rw [pow_add, mul_mul_mul_comm]
  exact (ha j hjk.1).rep.mul (hb k hjk.2).rep rfl

lemma Caps.upgrade (h : Caps A u P S) (hP : 1 ≤ P) (hs : 0 ≤ S)
    (hm : 1 ≤ M) (hv : Op (atPower A u) M) : Caps A u M (P*S) := by
  intro i hi
  cases i with
  | zero => simpa only [pow_zero, mul_one, op_jet_zero_iff] using hv
  | succ j =>
    apply (h _ hi).mono
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs _)
    exact (le_self_pow₀ hP (Nat.succ_ne_zero j)).trans
      (le_mul_of_one_le_left (pow_nonneg h.nn _) hm)

end LogRank.ScaleModel
