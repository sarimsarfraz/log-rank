module

public import LogRank.ScaleTransfer.ProductFilter

/-!
# Dual products and bounded sets of tests

The estimate on empirical means extends to a closure without changing
the radius. A bound on the pairings against two independent sets of
tests can then be distributed between the two factors of a product.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G X : Type} [Fintype H] [Fintype G] [Fintype X]
  {D : Set (H → ℂ)} {E : Set (G → ℂ)} {L k : ℕ}
  {v : X → H → ℂ} {c : X → ℂ} {M : ℝ}

lemma Raw.closed (h : Raw D L k v c) : Raw (closure D) L k v c := by
  intro j hj y hy
  obtain ⟨a,ha,hu⟩ := hy
  let u := y-avg a
  let T := Set.univ.pi fun _ : Fin L => D
  let S := {b : Fin L → H → ℂ | level v c k j (avg b + u) ≤ 4^k}
  have hT : T ⊆ S := by
    intro b hb
    exact h j hj _ ⟨b,Set.mem_univ_pi.mp hb,by rwa [add_sub_cancel_left]⟩
  have hS : IsClosed S := by
    apply isClosed_le _ continuous_const
    apply continuous_cnorm.comp
    exact (continuous_partial _ _ _ _).comp (by unfold avg; fun_prop)
  have ha' : a ∈ closure T := by
    rw [show T = _ from rfl,closure_pi_set]
    exact Set.mem_univ_pi.mpr ha
  have hh : level v c k j (avg a + u) ≤ 4^k := closure_minimal hT hS ha'
  unfold u at hh
  rwa [add_sub_cancel] at hh

lemma closure_bound (h : ∀ d ∈ D, cnorm d ≤ M) :
    ∀ d ∈ closure D, cnorm d ≤ M := by
  have hs : D ⊆ {d | cnorm d ≤ M} := fun _ => h _
  exact fun _ h => closure_minimal hs (isClosed_le continuous_cnorm continuous_const) h

def UnitTests (D : Set (H → ℂ)) (x : H → ℂ) : Prop :=
  ∀ d ∈ D, ‖x ⬝ᵥ d‖ ≤ 1

def HasPhases (D : Set (H → ℂ)) : Prop :=
  ∀ d ∈ D, ∀ a : ℂ, ‖a‖ = 1 → a • d ∈ D

def pairSet (D : Set (H → ℂ)) (E : Set (G → ℂ)) : Set (H × G → ℂ) :=
  {u | ∃ d ∈ D, ∃ e ∈ E, pair d e = u}

omit [Fintype H] [Fintype G] in
lemma pairSet_phases (hD : HasPhases D) : HasPhases (pairSet D E) := by
  rintro _ ⟨d,hd,e,he,rfl⟩ a ha
  refine ⟨a • d,hD _ hd _ ha,e,he,?_⟩
  funext p
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma phase_bound (hD : HasPhases D) {x : H → ℂ} (h : ∀ d ∈ D, (x ⬝ᵥ d).re ≤ M) :
    ∀ d ∈ D, ‖x ⬝ᵥ d‖ ≤ M := by
  intro d hd
  obtain ⟨a,ha,he⟩ := scale_phase (x ⬝ᵥ d)
  have hh := h _ (hD _ hd a ha)
  rwa [dotProduct_smul,smul_eq_mul,he,Complex.ofReal_re] at hh

lemma UnitTests.norm {x : H → ℂ} (h : UnitTests D x)
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) : cnorm x ≤ 1 :=
  cnorm_dual_bound fun _ hd => h _ (hD _ hd)

theorem distribute_tests {x : H → ℂ} {y : G → ℂ}
    (hD : ∀ d, cnorm d ≤ 1 → d ∈ D) (hM : ∀ d ∈ D, cnorm d ≤ M)
    (h : ∀ d ∈ D, ∀ e ∈ E, ‖x ⬝ᵥ d‖ * ‖y ⬝ᵥ e‖ ≤ 3) :
    ∃ x' y', UnitTests D x' ∧ UnitTests E y' ∧ pair x y = (3:ℂ) • pair x' y' := by
  by_cases hx : cnorm x = 0
  · refine ⟨0,0,fun _ _ => by simp,fun _ _ => by simp,?_⟩
    rw [cnorm_eq_zero.mp hx]
    funext p
    simp [pair]
  let S := (fun d => ‖x ⬝ᵥ d‖) '' D
  let r := sSup S
  have hs : BddAbove S := by
    refine ⟨cnorm x * M,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact (cs _ _).trans (mul_le_mul_of_nonneg_left (hM d hd) (cnorm_nn _))
  have hdx : cnorm x ∈ S := by
    refine ⟨unitDual x,hD _ (dual_le _),?_⟩
    dsimp only
    rw [dual_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)]
  have hr : 0 < r := ((cnorm_nn _).lt_of_ne (Ne.symm hx)).trans_le (le_csSup hs hdx)
  refine ⟨((r⁻¹:ℝ):ℂ) • x,((r/3:ℝ):ℂ) • y,?_,?_,?_⟩
  · intro d hd
    rw [smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact le_csSup hs ⟨d,hd,rfl⟩
  · intro e he
    rw [smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    by_cases hy : ‖y ⬝ᵥ e‖ = 0
    · rw [hy,mul_zero]; exact zero_le_one
    have hp := (norm_nonneg _).lt_of_ne (Ne.symm hy)
    have hbound : r ≤ 3/‖y ⬝ᵥ e‖ := by
      refine csSup_le ⟨_,hdx⟩ ?_
      rintro _ ⟨d,hd,rfl⟩
      exact (le_div_iff₀ hp).mpr (h d hd e he)
    linarith only [(le_div_iff₀ hp).mp hbound]
  funext p
  simp only [pair,Pi.smul_apply,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have hne : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

end LogRank.ScaleTransfer.Coord
