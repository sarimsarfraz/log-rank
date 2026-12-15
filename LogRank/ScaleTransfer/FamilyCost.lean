module

public import LogRank.ScaleTransfer.Pick

/-! Logarithmic list sizes and the budget for the stacked operators. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


def selectionPower : ℕ := 100000000

def listCost (S k : ℕ) : ℝ := 4 + (k:ℝ)*(S:ℝ)^20

def stackLimit (S : ℕ) : ℝ := (S:ℝ)^300000

def stackBudget (S : ℕ) : ℕ := S^400000

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}
variable {k : ℕ}

lemma logCard_addList (l : Family G) (Y : Gauge G) {t : ℕ} (A : Directions G t) :
    logCard (addList l Y A) ≤ logCard l + logCard (Signs t) := by
  refine le_trans ?_ (logCard_sum l (Signs t))
  unfold logCard
  refine log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr ?_) _)
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans_eq (card_univ (α := Signs t))) _)

lemma family_adm (hl : ∀ i, Y.adm (family l i)) {t : ℕ} (A : Directions G t) :
    ∀ i, Y.adm (family (addList l Y A) i) := by
  rintro ⟨x,hx⟩
  rcases mem_union.mp hx with hi|hi
  · exact hl ⟨_,hi⟩
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  exact direction_adm _ _ _

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

include r

lemma signs_cost :
    logCard (Signs (signCount S)) ≤ (S:ℝ)^20 := by
  have hs : Fits (S:ℝ) (signCount S) 14 :=
    ⟨r.two,by positivity,by rw [signCount,Nat.cast_pow]⟩
  exact (hs.finFun (Fits.boolean r.four) r.four).upper (by decide)

lemma next_count (hl : logCard l ≤ listCost S k)
    (Y : Gauge G) (A : Directions G (signCount S)) :
    logCard (addList l Y A) ≤ listCost S (k+1) := by
  refine (logCard_addList _ _ _).trans ?_
  have hh := add_le_add hl r.signs_cost
  unfold listCost at *
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
  exact hh

omit [Fintype G] in
lemma list_small (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k) :
    Fits (S:ℝ) (logCard l) 150 := by
  have hh : Fits (S:ℝ) k 128 :=
    ⟨r.two,by positivity,by exact_mod_cast hk⟩
  have h₄ := Fits.small r.two (by norm_num : (0:ℝ) ≤ 4) r.four
  exact ((h₄.add (hh.mul ((Fits.self r.two).pow 20))).lower (logCard_nn _) hl).mono
    (by decide)

lemma samples_fit : Fits (S:ℝ) (sampleCount S) 262144 :=
  ⟨r.two,by positivity,by
    rw [sampleCount,sampleSize,Nat.cast_pow,Nat.cast_pow,← pow_mul]⟩

lemma stack_big : (S:ℝ) ≤ stackBudget S := by
  rw [stackBudget,Nat.cast_pow]
  exact r.major (by decide)

lemma stack_size : stackLimit S ≤ stackBudget S := by
  rw [stackLimit,stackBudget,Nat.cast_pow]
  exact pow_le_pow_right₀ r.one (by decide)

lemma stack_lower : R ≤ stackLimit S := r.op_le.trans (r.major (by decide))

lemma input_cost {α : ℝ} (ha : 0 < α) (hh : 1/α ≤ S) :
    (sampleCount S:ℝ)*R/α ≤ stackLimit S := by
  rw [div_eq_mul_one_div]
  have h₁ := Fits.small r.two r.radius.le r.op_le
  have h₂ := Fits.small r.two (by positivity) hh
  exact ((r.samples_fit.mul h₁).mul h₂).upper (by decide)

omit [Fintype G] in
lemma swapped_count (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k) :
    logCard (Fin (sampleCount S) → Option l) ≤ (stackBudget S:ℝ) := by
  rw [stackBudget,Nat.cast_pow]
  exact (r.samples_fit.finFun (r.list_small hk hl).optType r.four).upper (by decide)


end Regime

end LogRank.ScaleTransfer.Coord
