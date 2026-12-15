module

public import LogRank.ComponentVector.Primitive
public import LogRank.Sections.Estimate
public import LogRank.Sections.Single
public import LogRank.UnitaryBasis

/-!
# Bounding the faithful image of a primitive block
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentVector
open GroupEntropy Interaction.Solvable Interaction.Clifford Module Real
open scoped Classical InnerProductSpace Matrix

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Action G E}

variable {R d n : ℕ} {B : ℝ}

theorem size_mono (R : ℕ) (hb : 1 ≤ B) (hd : 0 < d) (hle : d ≤ n) :
    Sections.cost (log R) B (4 * log d) d ≤ Sections.cost (log R) B (4 * log n) n := by
  have hl : 4 * log (d:ℝ) ≤ 4 * log (n:ℝ) :=
    mul_le_mul_of_nonneg_left (log_mono_nat hd hle) (by norm_num)
  have hr := log_natCast_nonneg R
  have hh : 0 ≤ log (R:ℝ) + B := by linarith
  have hh' : 0 ≤ 4 * log (d:ℝ) := mul_nonneg (by norm_num) (log_natCast_nonneg _)
  have hi := add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hl) hr)
    (mul_le_mul_of_nonneg_right hl hh)
  have hp := add_nonneg (mul_nonneg hr (add_nonneg zero_le_one hh')) (mul_nonneg hh' hh)
  exact add_le_add hi (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hi 2) (by norm_num))

theorem cost_mono (R : ℕ) (hb : 1 ≤ B) (hd : 0 < d) (hle : d ≤ n) :
    log d + Sections.cost (log R) B (4 * log d) d ≤
      log n + Sections.cost (log R) B (4 * log n) n :=
  add_le_add (log_mono_nat hd hle) (size_mono R hb hd hle)

variable [Nontrivial E] [Finite G]

theorem faithful_size (hu : Function.Injective U.ρ) (h : Primitive U) (he : EigenBound U R)
    (hs : Sections.Small G B) (hb : 1 ≤ B) :
    log (Nat.card G:ℝ) ≤ Sections.cost (log R) B (4 * log (finrank ℂ E)) (finrank ℂ E) := by
  let _ := Fintype.ofFinite G
  let _ : Nonempty (Fin (finrank ℂ E)) := ⟨⟨0,finrank_pos⟩⟩
  obtain ⟨C,s,hc,hcent⟩ := Sections.self_centralizing G
  have : (Sections.Joined s).Normal := hc.stable.normal
  obtain ⟨k,⟨P⟩⟩ := table_exists (Sections.Joined s)
  have hcard := Sections.single_support P (coords_inj hu) hc.commute hc.components
    (primitive_types h P)
  have hD : Sections.AbelianBound G (log R) := fun N _ _ =>
    log_mono_nat Nat.card_pos (scalar_size hu h he N)
  have hdb : 0 ≤ log (R:ℝ) + B := add_nonneg (log_natCast_nonneg _) (zero_le_one.trans hb)
  simpa only [Fintype.card_fin] using hc.order hcent hs hD hdb hcard U.coords (coords_inj hu)

theorem image_size (h : Primitive U) (he : EigenBound U R) (hs : Sections.Small G B)
    (hb : 1 ≤ B) :
    log (Nat.card (imageGroup U):ℝ) ≤
      Sections.cost (log R) B (4 * log (finrank ℂ E)) (finrank ℂ E) := by
  let _ : Finite (imageGroup U) := Finite.of_surjective _ (project_surj U)
  exact faithful_size (faithful_injective U) h.faithful he.faithful
    (hs.of_surjective _ (project_surj U)) hb

end LogRank.ComponentVector
