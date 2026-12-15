module
public import LogRank.Fractional.Margin.Group
public import LogRank.Fractional.Completion.Overlap

/-!
# Densities of majority profiles
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical

variable {G : Type} [Group G] {T D S : Finset G} {τ : ℝ}

lemma profile_density_aux (T D S : Finset G) (hs : S.Nonempty)
    (h : ∀ x ∈ D, ((S.filter fun y => x*y ∉ T).card:ℝ) ≤ τ * S.card) :
    (1-τ) * D.card ≤ (T.card:ℝ) := by
  have hc (x : G) (hx : x ∈ D) :
      (1-τ)*S.card ≤ ((S.filter fun y => x*y ∈ T).card:ℝ) := by
    have hh := card_filter_add_card_filter_not (s := S) (fun y => x*y ∈ T)
    have hh' : ((S.filter fun y => x*y ∈ T).card:ℝ) +
        ((S.filter fun y => x*y ∉ T).card:ℝ) = S.card := by exact_mod_cast hh
    linarith only [h x hx,hh']
  have hv (y : G) : (D.filter fun x => x*y ∈ T).card ≤ T.card :=
    card_le_card_of_injOn (fun x => x*y) (fun _ hx => (mem_filter.mp hx).2)
      (mul_left_injective y).injOn
  have he : ∑ x ∈ D, (S.filter fun y => x*y ∈ T).card ≤ S.card*T.card := by
    rw [sum_filter_swap]
    exact (sum_le_sum (fun y _ => hv y)).trans_eq (by rw [sum_const,smul_eq_mul])
  have he' : ∑ x ∈ D, ((S.filter fun y => x*y ∈ T).card:ℝ) ≤ (S.card:ℝ)*T.card :=
    by exact_mod_cast he
  have hk := (sum_le_sum hc).trans he'
  rw [sum_const,nsmul_eq_mul] at hk
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (card_pos.mpr hs) : 0 < (S.card:ℝ))
  linarith only [hk]

lemma Profile.density (hp : Profile (fun x y => x*y ∈ T) S τ D) :
    (1-τ) * D.card ≤ (T.card:ℝ) := by
  apply profile_density_aux T D S hp.nonempty
  intro x hx
  convert hp.yes x hx using 1
  congr 2
  ext; simp

variable [Fintype G]

def Minority (T : Finset G) (τ : ℝ) : Prop :=
  (T.card:ℝ) ≤ τ * Fintype.card G ∨ (Tᶜ.card:ℝ) ≤ τ * Fintype.card G

lemma Profile.mixed (hp : Profile (fun x y => x*y ∈ T) S τ D) (ht : ¬ Minority T τ) :
    D.Nonempty ∧ Dᶜ.Nonempty := by
  have h₁ := hp.density
  have h₂ : (1-τ) * Dᶜ.card ≤ (Tᶜ.card:ℝ) := by
    apply profile_density_aux _ _ _ hp.nonempty
    intro x hx
    have he : (S.filter fun y => x*y ∉ Tᶜ) = (S.filter fun y => x*y ∈ T) := by
      ext; simp
    rw [he]
    convert hp.no x (mem_compl.mp hx) using 1
    congr 2
    ext; simp
  have hc : (Tᶜ.card:ℝ) + T.card = Fintype.card G := by
    exact_mod_cast card_compl_add_card T
  have hd : (Dᶜ.card:ℝ) + D.card = Fintype.card G := by
    exact_mod_cast card_compl_add_card D
  constructor
  · by_contra hn
    rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn),Nat.cast_zero,add_zero] at hd
    rw [hd] at h₂
    exact ht (Or.inl (by linarith only [hc,h₂]))
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_add] at hd
  rw [hd] at h₁
  exact ht (Or.inr (by linarith only [hc,h₁]))

end LogRank.Fractional.Margin
