module

public import LogRank.ScaleTransfer.Rates

/-! A rare independent pass failure forces large information in the selected block. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] [DecidableEq H] [DecidableEq G]
  {μ : Law X} {a : Signal μ H} {d : Signal μ G}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {F M R B : ℝ} {b₀ b ℓ g g' s t m : ℕ}

structure ReadFit (q i j h m : ℕ) (F M R B : ℝ) (b₀ b ℓ g g' s t : ℕ) : Prop where
  divide : DivisionFit F M R b ℓ g g' s t
  level : 0 ≤ B
  cover : R ≤ 64 * precision B * (M-1)
  first : (i:ℝ)*512 ≤ 4^b
  second : (j:ℝ)*512 ≤ 4^b
  local_size : GaugeSize q h M b₀ b
  output_size : GaugeSize q h M b₀ ℓ
  lower : ℓ ≤ m
  upper : (m:ℝ) ≤ 2*spacing*ℓ

theorem forced_information
    (h : ReadFit (Fintype.card J) (Fintype.card I) (Fintype.card Y.J) (Fintype.card N.J)
      m F M R B b₀ b ℓ g g' s t)
    (hm : MapBounds A Y C R) (hN : ∀ j, Bound (N.B j) (M-1))
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    (hr : failure μ N C (precision B) a.v d.v ≤ exp (-(rarity B R m))) :
    B*m < (a.copies (s+2*ℓ)).II (d.copies (t+2*ℓ)) := by
  obtain ⟨V,hv⟩ := product_filter h.local_size hN
  obtain ⟨O,ho⟩ := product_filter h.output_size hN
  have hi := independent_bound h.divide hm h.first h.second hv ho ha (precision_pos _) h.cover
  have hh := independent_rate h.divide.length h.level (zero_le_one.trans h.divide.op)
    h.lower h.upper hr
  have he : 0 ≤ exponent B m := by
    have := h.level
    unfold exponent
    positivity
  refine (exponent_large (h.divide.length.trans_le h.lower) h.level).trans_le ?_
  exact scored_information h.divide hm h.first h.second hv ho ha (threshold_pos _)
    (threshold_small h.divide.length) he (hi.trans hh)

#print axioms forced_information

end LogRank.ScaleTransfer.Coord
