module
public import LogRank.Stretched.Square.Model
public import LogRank.Stretched.Exchange
public import LogRank.Fourier

/-!
# Extracting individual summands by character averaging

Several labels can have exactly the same set of parents. Fourier
inversion on the label group recovers each coefficient separately.
Averaging absolute values then pays for any single guess on that set.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem extract (s : Finset G) (v : G → ℂ) {a : G} (ha : a ∈ s) :
    ‖v a‖ ≤ (uniform (AddChar G ℂ)).E fun χ => ‖∑ b ∈ s, v b * χ b‖ := by
  have he : (∑ χ : AddChar G ℂ, (∑ b ∈ s, v b * χ b) * conj (χ a)) =
      v a * Fintype.card G := by
    simp_rw [sum_mul,mul_assoc,← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv,
      ← AddChar.map_sub_eq_div]
    rw [sum_comm]
    simp_rw [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero]
    simp [mul_ite,ha]
  rw [uniform_E,AddChar.card_eq,le_div_iff₀ (by positivity)]
  have hb := norm_sum_le univ (fun χ : AddChar G ℂ => (∑ b ∈ s, v b * χ b) * conj (χ a))
  rw [he] at hb
  simpa only [norm_mul,Complex.norm_natCast,RCLike.norm_conj,AddChar.norm_apply,mul_one] using hb

def singleMass (η : Law G) (K : ℝ) (σ : G → ℂ) (s : Finset I) : ℝ :=
  (uniform (AddChar G ℂ)).E fun χ =>
    (η.samples I).E fun x => ‖poly η K σ χ x s‖

theorem singleMass_nn (η : Law G) (K : ℝ) (σ : G → ℂ) (s : Finset I) :
    0 ≤ singleMass η K σ s :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => norm_nonneg _

theorem guess_le_single (η : Law G) (K : ℝ) (σ : G → ℂ) (hu : ∀ a, ‖σ a‖ = 1)
    (s : Finset I) (j : I) (g : (I → G) → G) :
    (Rows.draw η I).prob (fun t => Rows.J η K t.1 (t.2 j) = s ∧ t.2 j = g t.1) ≤
      singleMass η K σ s := by
  let mark (P : Prop) : ℝ := if P then 1 else 0
  let hit (x : I → G) (a : G) : ℝ := mark (Rows.J η K x a = s ∧ a = g x)
  rw [prob_E,singleMass,E_comm]
  have hh := Rows.E_p η j hit
  simp only [hit,mark] at hh
  rw [hh]
  refine (η.samples I).E_mono fun x hx => ?_
  rw [sum_eq_single (g x)]
  · by_cases h : Rows.J η K x (g x) = s
    · rw [ite_eq_left ⟨h,rfl⟩,mul_one]
      let v (a : G) := (Rows.p η (Fintype.card I) (∑ i, x i) a : ℂ) * σ a
      apply le_trans _ (extract (univ.filter fun a => Rows.J η K x a = s) v
        (mem_filter.mpr ⟨mem_univ _,h⟩))
      unfold v
      rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact le_abs_self _
    rw [ite_eq_right (fun h' => h h'.1),mul_zero]
    exact E_nonneg _ fun _ => norm_nonneg _
  · intro a _ ha
    rw [ite_eq_right (fun h' => ha h'.2),mul_zero]
  · intro h
    exact (h (mem_univ _)).elim

end LogRank.Stretched
