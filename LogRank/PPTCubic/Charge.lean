module
public import LogRank.PPTCubic.Norm

/-!
# Information cost of separating a set with a directional test
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {T : Mat (I × I)} {B δ : ℝ}

def pure {u : I → ℝ} (h : UnitVec u) : State I where
  A := ray u
  psd := ray_psd _
  tr := by rw [ray_trace,show ∑ i, u i^2 = 1 from h,Complex.ofReal_one]

lemma score_mass {A : Matrix (I × I) J ℂ} (ht : T.IsHermitian)
    (ρ σ : State I) (ha : A * Aᴴ = ρ.A ⊗ₖ σ.A) :
    score (T*T) ρ σ = mass (T*A) := by
  rw [mass,hs,conjTranspose_mul,ht.eq,Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc T T,Matrix.mul_assoc,ha]
  rfl

lemma state_mass [DecidableEq I] (σ : State I) : mass σ.factor = 1 := by
  rw [mass,hs,trace_mul_comm,σ.factor_right,σ.tr,Complex.one_re]

lemma score_bound (ht : T.IsHermitian) (hb : Bounded T B) (ρ σ : State I) :
    score (T*T) ρ σ ≤ B^2 := by
  rw [score_mass ht ρ σ (product_factor ρ σ)]
  exact (hb.mass_mul _).trans_eq (by rw [factor_mass,mul_one])

lemma score_direction {u : I → ℝ} (h : UnitVec u) (ht : T.IsHermitian)
    (hb : Bounded (sectionAt T u) B) (σ : State I) :
    score (T*T) (pure h) σ ≤ B^2 := by
  have he : (place u * σ.factor) * (place u * σ.factor)ᴴ = (pure h).A ⊗ₖ σ.A := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (place u),σ.factor_right,place_state]
    rfl
  rw [score_mass ht _ _ he,← Matrix.mul_assoc]
  exact (hb.mass_mul _).trans_eq (by rw [state_mass,mul_one])

/-- The information budget is quadratic in the ratio of the action bound
to the observable separation. -/
theorem charge (ρ : X → State I) (ht : T.IsHermitian) (hpt : pt T = T) (hB : 0 < B)
    (hb : ∀ x σ, score (T*T) (ρ x) σ ≤ B^2) (hδ : 0 < δ)
    (hs : ∀ x y, x ≠ y → δ ≤ form T ((ρ x).A-(ρ y).A) ((ρ x).A-(ρ y).A)) :
    log (Fintype.card X) ≤ 4 * (32*B/δ)^2 * log (Fintype.card I)^2 := by
  rcases le_or_gt 2 (Fintype.card X) with hn|hn
  swap
  · have he : Fintype.card X = 0 ∨ Fintype.card X = 1 := by omega
    rcases he with e|e <;> simp only [e,Nat.cast_zero,Nat.cast_one,log_zero,log_one] <;> positivity
  have hX : (univ : Finset X).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  let μ := Sim.flat univ hX
  obtain ⟨m,hm,hk,he⟩ := Limit.order (holevo_nn μ ρ) (show 0 < δ/(32*B) by positivity)
  obtain ⟨p,hp,hi,htest⟩ := directional_universal μ ρ m hm
  have hd (M : Mat I) : Moment μ ρ M T B :=
    fun σ _ => μ.E_le_of_forall_le fun x _ => hb x (σ x)
  have hr := htest ρ T B ⟨ht,hB.le,hd _,by rw [hpt]; exact hd _⟩
  have hu : p.E Sim.mismatch ≤ 1/16 := by
    have h : δ * p.E Sim.mismatch ≤ p.E (fun z =>
        form T ((ρ z.1).A - (ρ z.2).A) ((ρ z.1).A - (ρ z.2).A)) := by
      rw [← Law.E_mul_left]
      refine p.E_mono fun ⟨x,y⟩ _ => ?_
      by_cases h : x = y
      · simp [h,Sim.mismatch,form]
      rw [Sim.mismatch,ite_eq_right h,mul_one]
      exact hs x y h
    rw [secant_loss hp] at h
    have ht' := ((le_abs_self _).trans hr).trans (mul_le_mul_of_nonneg_left he hB.le)
    rw [show B * (δ/(32*B)) = δ/32 by field_simp] at ht'
    apply le_of_mul_le_mul_left _ hδ
    linarith only [h,ht']
  have hl := Sim.info_lower hn (μ:=μ)
    (fun x => by simpa only [card_univ] using Sim.flat_le hX x) hp hu
  refine hl.trans ((mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_right hk (holevo_nn μ ρ))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  rw [show 4 * (holevo μ ρ / (δ/(32*B))^2 * holevo μ ρ) =
    4 * (32*B/δ)^2 * (holevo μ ρ)^2 by field_simp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (holevo_nn _ _) (holevo_le _ _) 2)
    (by positivity)

end LogRank.PPT.Cubic
