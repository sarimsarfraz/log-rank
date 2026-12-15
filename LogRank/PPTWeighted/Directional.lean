module
public import LogRank.PPTWeighted.Path

/-!
# Passing the marginal constraints to the limiting table
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Table Limit

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {μ : Law X} {ρ : X → State I} {σ : X → State J}
    {T : Mat (I × J)} {B D : ℝ} {q : Law (X × X)} {m : ℕ}

lemma restrict_moment {M : Mat J} (h : Moment μ ρ M T B) (u : State J) :
    Moment (restricted μ) (fun x => ρ x.val) M T B := by
  intro γ he
  let γ' (x : X) := if h : 0 < μ x then γ ⟨x,h⟩ else u
  have hh : (fun x : Limit.Support μ => γ' x.val) = γ := by
    funext x
    simp [γ',x.property]
  have hm : (mean μ γ').A = M := by rw [← restricted_mean,hh,he]
  have hs := h γ' hm
  rw [← restricted_E] at hs
  simpa only [show ∀ x : Limit.Support μ,
    γ' x.val = γ x from fun x => congrFun hh x] using hs

lemma restrict_directional (h : Directional μ ρ σ T B) :
    Directional (restricted μ) (fun x => ρ x.val) (fun x => σ x.val) T B := by
  rw [Directional,restricted_mean]
  exact ⟨h.1,h.2.1,restrict_moment h.2.2.1 (mean μ σ),restrict_moment h.2.2.2 (mean μ σ)⟩

lemma eventual_directional (h : Directional μ ρ σ T B) (U : State I) (V : State J)
    (hd : B < D) :
    ∀ᶠ n in atTop, Directional μ (fun x => smooth n U (ρ x))
      (fun x => smooth n V (σ x)) T D := by
  have hρ := fun x => smooth_tendsto U (ρ x)
  have hm := mean_tendsto μ (σ:=fun n x => smooth n V (σ x))
    (fun x => smooth_tendsto V (σ x))
  have hd' : B^2 < D^2 := by nlinarith only [h.2.1,hd]
  filter_upwards [moment_eventually h.2.2.1 hd' (ρ' := fun n x => smooth n U (ρ x)) hρ hm,
    moment_eventually h.2.2.2 hd' (ρ' := fun n x => smooth n U (ρ x)) hρ hm.transpose]
    with n h₁ h₂
  exact ⟨h.1,h.2.1.trans hd.le,h₁,h₂⟩

variable [DecidableEq X] [DecidableEq I] [DecidableEq J]

theorem Path.directional_aux (h : Path μ ρ m q) (ht : Directional μ ρ σ T B) (hd : B < D) :
    |μ.E (fun x => score T (ρ x) (σ x)) -
      q.E (fun z => score T (ρ z.1) (σ z.2))| ≤ D * √(2 * holevo μ σ / m) := by
  obtain ⟨U,hp,f,hU,hf,hl,ha⟩ := h
  obtain ⟨V,hV⟩ := full (mean μ σ)
  have hd' : 0 < D := ht.2.1.trans_lt hd
  let t : ℕ → X × X → ℝ := fun n z => hp n z
  have hr : Tendsto (fun n => D * √(2*((coin n).H + holevo μ σ)/m)) atTop
      (𝓝 (D * √(2*holevo μ σ/m))) := by
    simpa only [zero_add] using ((((coin_zero.add_const (holevo μ σ)).const_mul 2).div_const
      (m:ℝ)).sqrt).const_mul D
  refine le_of_tendsto_of_tendsto (loss_limit μ T U ρ V σ hf (p:=t)
    (q:=fun z => q z) hl) (hr.comp hf.tendsto_atTop) ?_
  filter_upwards [hf.tendsto_atTop.eventually (eventual_directional ht U V hd)] with n hT
  obtain ⟨p,G,hG,hcontrol⟩ := ha (f n)
  let σ' (x : X) := smooth (f n) V (σ x)
  have hσ : ∀ x, (σ' x).A.PosDef := fun _ => smooth_pos _ hV _
  have hedge := safe_of_directional hG (fun x => smooth_pos (f n) hU (ρ x))
    hσ hT (le_refl _) (le_refl 0) m
  have hstep := hcontrol σ' hσ T ht.1 (D^2) 0 (by positivity) (le_refl 0) hedge
  rw [add_zero,Real.sqrt_sq hd'.le] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (holevo_upper μ (f n) V σ) (by norm_num))
    (Nat.cast_nonneg _))) hd'.le)

theorem Path.directional (h : Path μ ρ m q) (ht : Directional μ ρ σ T B) :
    |μ.E (fun x => score T (ρ x) (σ x)) -
      q.E (fun z => score T (ρ z.1) (σ z.2))| ≤ B * √(2 * holevo μ σ / m) := by
  have hl : Tendsto (fun n => (B+step n)*√(2*holevo μ σ/m)) atTop
      (𝓝 (B * √(2*holevo μ σ/m))) := by
    simpa only [add_zero] using (step_zero.const_add B).mul_const √(2*holevo μ σ/m)
  exact ge_of_tendsto hl (Eventually.of_forall fun n => h.directional_aux ht
    (lt_add_of_pos_right B (step_pos n)))

end LogRank.PPT.Weighted
