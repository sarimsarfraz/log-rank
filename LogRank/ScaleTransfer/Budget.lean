module

public import LogRank.ScaleTransfer.PowerSizes

/-! Selecting the lengths of the two readouts inside a block. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {T q i j h m u : ℕ} {F R B : ℝ}

structure Budget (T q i j h : ℕ) (F R B : ℝ) : Prop where
  large : 10^100 ≤ T
  slack : gap ≤ F
  slack_le : F ≤ T
  op : 1 ≤ R
  op_le : R ≤ T
  rate : 0 ≤ B
  rate_le : B ≤ T
  tolerance : 1/precision B ≤ T
  factors : (q:ℝ) ≤ T
  first : log (2+(i:ℝ)) ≤ T
  second : log (2+(j:ℝ)) ≤ T
  output : log (2+(h:ℝ)) ≤ T

lemma Budget.scale (b : Budget T q i j h F R B) : 512 ≤ (T:ℝ) := by
  exact_mod_cast le_trans (by norm_num : (512:ℕ) ≤ 10^100) b.large

lemma Budget.large_real (b : Budget T q i j h F R B) : (10:ℝ)^100 ≤ T := by
  exact_mod_cast b.large

lemma Budget.product (b : Budget T q i j h F R B) {x : ℝ} (hx : 0 ≤ x) (he : x ≤ T) :
    x*R ≤ (T:ℝ)^5-1 := by
  have h2 : 2 ≤ (T:ℝ) := by linarith only [b.scale]
  have hR := Fits.small h2 (zero_le_one.trans b.op) b.op_le
  have h := (((Fits.small h2 hx he).mul hR).add (Fits.one h2)).upper
    (by decide : _ ≤ 5)
  linarith only [h]

lemma Budget.cover (b : Budget T q i j h F R B) :
    R ≤ 64*precision B*((T:ℝ)^5-1) := by
  have hp := precision_pos B
  have he := b.product (by positivity) b.tolerance
  rw [one_div,inv_mul_le_iff₀ hp] at he
  have hR := b.op
  linarith only [he,hR]

lemma spacing_pos : 0 < spacing := by norm_num [spacing]

lemma blocks_large (hT : 10^100 ≤ T) (hm : T^128 ≤ m) : T^126 ≤ m/spacing := by
  rw [Nat.le_div_iff_mul_le spacing_pos]
  have h1 : spacing ≤ T := (by norm_num [spacing] : spacing ≤ 10^100).trans hT
  have h2 : 1 ≤ T := spacing_pos.trans_le h1
  refine le_trans (Nat.mul_le_mul_left _ h1) ?_
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right h2 (by decide : 126+1 ≤ 128)).trans hm

lemma blocks_upper (h : 0 < m/spacing) : (m:ℝ) ≤ 2*spacing*(m/spacing:ℕ) := by
  have h₁ := Nat.lt_div_mul_add (a := m) spacing_pos
  have h₂ : spacing ≤ m/spacing*spacing := Nat.le_mul_of_pos_left _ h
  have h₃ : m ≤ 2*spacing*(m/spacing) := by
    rw [mul_assoc,Nat.mul_comm spacing]
    omega
  exact_mod_cast h₃

lemma group_fit (g : ℕ) (hg : 1 ≤ g) (m : ℕ) :
    2*(m/spacing)*g ≤ g*m - 2*(m/spacing) := by
  let l := m/spacing
  have h : 4*l ≤ m := le_trans (Nat.mul_le_mul_right _ (by norm_num [spacing] : 4 ≤ spacing))
    (Nat.mul_div_le _ _)
  apply Nat.le_sub_of_add_le
  calc
    _ ≤ 2*l*g + 2*l*g := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hg) _
    _ = g*(4*l) := by ring
    _ ≤ g*m := Nat.mul_le_mul_left g h

lemma group_fit_second (m : ℕ) :
    2*(m/spacing)*10^60 ≤ m - 2*(m/spacing) := by
  have h := Nat.mul_div_le m spacing
  apply Nat.le_sub_of_add_le
  calc
    _ = (2*10^60+2)*(m/spacing) := by ring
    _ ≤ spacing*(m/spacing) := Nat.mul_le_mul_right _ (by norm_num [spacing])
    _ ≤ m := h

theorem Budget.read_fit (b : Budget T q i j h F R B) (hu : F^2 ≤ (2:ℝ)^u)
    (hm : T^128 ≤ m) :
    ReadFit q i j h m F ((T:ℝ)^5) R B (T^2) (T^64) (m/spacing)
      (2^u) (10^60) (2^u*m-2*(m/spacing)) (m-2*(m/spacing)) := by
  have ht : 1 ≤ T := le_trans (by norm_num : 1 ≤ (10:ℕ)^100) b.large
  have hk := blocks_large b.large hm
  have hp : 0 < m/spacing := lt_of_lt_of_le (pow_pos ht _) hk
  have hsq := b.product (gap_pos.le.trans b.slack) b.slack_le
  have hT : (T:ℝ)^2 ≤ ((T^64:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right ht (by decide : 2 ≤ 64)
  refine ⟨⟨b.slack,b.op,hsq,pow_pos ht _,hp,?_,?_,group_fit _ (one_le_pow₀ (by norm_num)) _,
    group_fit_second _,size_of_division b.scale hk⟩,b.rate,b.cover,
    cards_fit b.scale b.first hT,cards_fit b.scale b.second hT,
    size_of_gauge b.scale b.factors b.output le_rfl,
    size_of_gauge b.scale b.factors b.output ((Nat.pow_le_pow_right ht (by decide)).trans hk),
    Nat.div_le_self _ _,blocks_upper hp⟩
  · push_cast
    exact hu.trans (le_add_of_nonneg_right zero_le_one)
  norm_num [gap]

end LogRank.ScaleTransfer.Coord
