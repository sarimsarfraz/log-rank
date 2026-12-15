module
public import LogRank.Stretched.Catalog

/-! A strong label cannot be recovered from a short list determined by
the other inputs. No independence of the predictions is used. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B G I : Type} [Fintype Ω] [Fintype G]

theorem rare_list (μ : Law Ω) (F : Ω → B) (Z : Ω → G) (P : Ω → Finset G)
    {A u : ℝ} (hu : 0 ≤ u)
    (hP : ∀ x y, F x = F y → P x = P y) (hc : ∀ x, ((P x).card : ℝ) ≤ A) :
    μ.prob (fun x => (posterior μ F x).push Z (Z x) < u ∧ Z x ∈ P x) ≤ A * u := by
  let Bad (x : Ω) := (posterior μ F x).push Z (Z x) < u ∧ Z x ∈ P x
  suffices μ.prob Bad ≤ A * u from this
  rw [prob_E, ← E_posterior μ F]
  refine μ.E_le_of_forall_le fun x hx => ?_
  let ν := posterior μ F x
  let R (a : G) (y : Ω) := Z y = a ∧ ν.push Z a < u
  have hh (a : G) (_ : a ∈ P x) : ν.prob (R a) ≤ u := by
    by_cases h : ν.push Z a < u
    · rw [push_eq_prob] at h
      exact (ν.prob_mono fun _ hy => hy.1).trans h.le
    simpa [R,h,prob] using hu
  rw [← prob_E]
  apply le_trans _ ((prob_union_le ν (P x) R hh).trans (mul_le_mul_of_nonneg_right (hc x) hu))
  refine prob_mono_on ν fun y hy h => ?_
  have he := ((posterior_pos_iff μ F hx y).mp hy).2
  have hl := h.1
  rw [posterior_eq μ F he] at hl
  exact ⟨Z y,hP y x he ▸ h.2,rfl,hl⟩

variable [AddCommGroup G] [Fintype I] [DecidableEq I]

def EraseLaw (η : Law G) (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∀ i j : I, ∀ t, 0 < Rows.draw η I t →
    (posterior (Rows.draw η I) (view Prod.fst (univ.erase i)) t).push
      (fun y => y.2 j) (t.2 j) =
    Rows.F η (Fintype.card I) ((∑ k, t.1 k) - t.1 i) (t.2 j)

theorem prob_strong_list_of (η : Law G) (K : ℝ) (i j : I)
    (P : (I → G) → Finset G) {A : ℝ}
    (hP : ∀ x y, (∀ k, k ≠ i → x k = y k) → P x = P y) (hc : ∀ x, ((P x).card : ℝ) ≤ A)
    (hk : 1 ≤ K) (he : EraseLaw η I) :
    (Rows.draw η I).prob (fun t => i ∈ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∈ P t.1)
      ≤ A * K ^ (-(1/50:ℝ)) := by
  refine le_trans ?_ (rare_list (Rows.draw η I) (view Prod.fst (univ.erase i))
    (fun t => t.2 j) (fun t => P t.1) (rpow_nonneg (zero_le_one.trans hk) _) ?_ (fun t => hc t.1))
  · refine prob_mono_on _ fun t ht h => ⟨?_,h.2⟩
    rw [he i j t ht]
    exact (mem_filter.mp h.1).2
  intro x y h
  exact hP _ _ fun k hk => congrFun h ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩

end LogRank.Stretched
