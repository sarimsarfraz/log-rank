module

public import LogRank.ScaleTransfer.PreparedPair

/-! A lower bound on mutual information from the measured signal pair. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {a : Signal μ H} {d : Signal μ G}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {F M R : ℝ} {b ℓ g g' s t : ℕ}
  {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

lemma prepared_read (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    {P : Mat (Fin (s+2*ℓ) → H)} {P' : Mat (Fin (t+2*ℓ) → G)}
    (hP : Prepared (a.copies (s+2*ℓ))
      ((blockRoot (firstList A V F) (s+2*ℓ))ᵀ * blockRoot (firstList A V F) (s+2*ℓ)) P)
    (hP' : Prepared (d.copies (t+2*ℓ))
      ((blockRoot (observations Y b) (t+2*ℓ))ᵀ * blockRoot (observations Y b) (t+2*ℓ)) P')
    {B : Matrix ((Fin ℓ → ∀ i, W i) × ((Fin (s+ℓ) → H) × (Fin (t+ℓ) → G)))
      ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) ℝ}
    (hB : ∀ v w, B *ᵥ powerPair (s+2*ℓ) (t+2*ℓ) v w =
      observable (firstList A V F) (observations Y b) C O (s+ℓ) (t+ℓ) v w)
    (x : X) (hx : 0 < μ x) (z : ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) → ℝ) :
    |powerPair (s+2*ℓ) (t+2*ℓ) (a.v x) (d.v x) ⬝ᵥ (P ⊗ₖ P') *ᵥ z| ≤
      vnorm z / 16 + 100^ℓ * vnorm (B *ᵥ (P ⊗ₖ P') *ᵥ z) := by
  obtain ⟨c,hc,he⟩ := pair_supported hP hP' z
  let v := fun i : ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) × X × X => a.v i.2.1
  let w := fun i : ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) × X × X => d.v i.2.2
  change (P ⊗ₖ P') *ᵥ z = combine c (fun i => powerPair (s+2*ℓ) (t+2*ℓ) (v i) (w i)) at he
  have hb := (ha x hx).real_read h hm hv ho v w c (fun i hi => (ha _ (hc i hi)).member)
  have hn := pair_norm hP hP' z
  rw [he,combine_apply] at hn
  simp only [filtered_kron] at hn
  rw [he,combine_apply]
  simp only [hB]
  exact hb.trans (add_le_add (div_le_div_of_nonneg_right hn (by norm_num)) le_rfl)


theorem scored_information [DecidableEq H] [DecidableEq G]
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hi : (Fintype.card I:ℝ)*512 ≤ 4^b) (hj : (Fintype.card Y.J:ℝ)*512 ≤ 4^b)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    {θ B : ℝ} (hθ : 0 < θ) (hlt : 100^ℓ*θ ≤ 1/16) (hB : 0 ≤ B)
    (hind : μ.E (fun y => μ.E (fun x =>
      vnorm (observable (firstList A V F) (observations Y b) C O (s+ℓ) (t+ℓ)
        (a.v x) (d.v y))^2)) ≤ θ^2 * exp (-B)) :
    B/2 - log 2 ≤ (a.copies (s+2*ℓ)).II (d.copies (t+2*ℓ)) := by
  obtain ⟨P,hP⟩ := prepared_blocks a (firstList A V F) h.step hi
    (fun x hx => first_small hv h.slack_ge h.op h.size hm.first
      (ha x hx).left.le (ha x hx).tests) (s+2*ℓ)
  obtain ⟨P',hP'⟩ := prepared_blocks d (observations Y b) h.step hj
    (fun x hx => second_small Y (ha x hx).adm b) (t+2*ℓ)
  obtain ⟨T,hT⟩ := measurement (firstList A V F) (observations Y b) C O s t
  refine filtered_test (A := T) hP hP' (by positivity) hθ hlt hB
    (prepared_read h hm hv ho ha hP hP' hT) ?_
  change μ.E (fun y => μ.E (fun x =>
    vnorm (T *ᵥ powerPair (s+2*ℓ) (t+2*ℓ) (a.v x) (d.v y))^2)) ≤ _
  simpa only [hT] using hind

end LogRank.ScaleTransfer.Coord
