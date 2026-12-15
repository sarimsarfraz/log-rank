module

public import LogRank.MarkedPoly.Spec

/-!
# A predicted pair on the same sum fiber

On the actual sample decode using the predicted marked union and
the true labels. Resampling determines each predicted mass exactly.
The decoder may return malformed records, in which case no mass
is assigned.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

omit [Fintype Δ] [Nonempty Δ]

lemma weight_nonneg (μ : Law A) (l : A × A) : 0 ≤ weight μ l :=
  div_nonneg (nn _ _) (nn _ _)

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

def β (x : Ω) (a : A) (t : Tag M) :=
  (S.post x).prob fun y => S.score y = a ∧ S.tag y = t

def predicts (y : Ω) (p : RecPair A M) : Prop :=
  S.emits (S.tag y) (labels (S.record y)) ∧ S.decode (S.tag y) (labels (S.record y)) = p

def predicted (x : Ω) (p : RecPair A M) : ℝ :=
  (S.post x).prob fun y => S.predicts y p

section
omit [AddCommMonoid A]

theorem predicted_nn (x : Ω) (p : RecPair A M) : 0 ≤ S.predicted x p := prob_nn _ _

theorem predicts_iff {y : Ω} {p : RecPair A M} :
    S.predicts y p ↔ p ∈ S.ready ×ˢ S.ready ∧ S.decode (code p) (labels p) = p ∧
      S.tag y = code p ∧ labels (S.record y) = labels p := by
  constructor
  · rintro ⟨⟨hr,ht,hl⟩,rfl⟩
    exact ⟨hr,by rw [ht,hl],ht.symm,hl.symm⟩
  rintro ⟨hr,hd,ht,hl⟩
  simp only [predicts,ht,hl,emits,hd,hr,and_self]

theorem predict_success {y : Ω} (hy : S.success y) (p : RecPair A M) :
    S.predicts y p ↔ S.record y = p := by
  have hh : S.predicts y (S.record y) := by
    unfold predicts emits
    simp only [hy.2.2.1,hy.1,hy.2.1,and_self]
  rw [predicts,hy.2.2.1,and_iff_right hh.1]

end

variable {S}

omit [Fintype M] in
theorem post_resample (h : S.Resample) {x : Ω} (hx : 0 < S.ν x)
    (f : Tag M → A × A → ℝ) :
    (S.post x).E (fun y => f (S.tag y) (labels (S.record y))) =
    (S.post x).E (fun y => ∑ l with total l = S.score y, weight S.μ l * f (S.tag y) l) := by
  have hp := Heat.fiber_pos S.ν S.prior hx
  unfold post Heat.posterior
  rw [E_condition _ _ hp,E_condition _ _ hp]
  refine congrArg (· / _) ?_
  refine (h (fun b t _ l => if b = S.prior x then f t l else 0)).trans ?_
  refine E_congr _ fun y _ => ?_
  by_cases he : S.prior y = S.prior x <;> simp only [he,ite_true,ite_false,mul_zero,sum_const_zero]

lemma reweight (h : S.Resample) {x : Ω} (hx : 0 < S.ν x) (t : Tag M) (l : A × A) :
    (S.post x).prob (fun y => S.tag y = t ∧ labels (S.record y) = l) =
      S.β x (total l) t * weight S.μ l := by
  rw [prob_E,β,prob_E,← E_mul_right]
  let f := fun t' l' => if t' = t ∧ l' = l then (1:ℝ) else 0
  refine (Eq.trans ?_ (post_resample h hx f)).trans ?_
  · refine E_congr _ fun _ _ => ?_
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  refine E_congr _ fun y _ => ?_
  rw [sum_filter,sum_eq_single l]
  · by_cases h₁ : S.tag y = t <;> by_cases h₂ : S.score y = total l <;>
      simp [f,h₁,h₂]
    exact fun h' => (h₂ h'.symm).elim
  · intro l' _ hn
    simp [f,hn]
  exact fun hn => (hn (mem_univ l)).elim

theorem predicted_eq (h : S.Resample) {x : Ω} (hx : 0 < S.ν x)
    {p : RecPair A M} (hp : p ∈ S.ready ×ˢ S.ready) :
    S.predicted x p =
      if S.decode (code p) (labels p) = p then S.β x (level p) (code p) * weight S.μ (labels p)
      else 0 := by
  by_cases he : S.decode (code p) (labels p) = p
  · rw [ite_eq_left he,level,← reweight h hx]
    simp only [predicted,S.predicts_iff,hp,he,true_and]
  simp [predicted,S.predicts_iff,he,prob]

end Scheme

end LogRank.MarkedPoly
