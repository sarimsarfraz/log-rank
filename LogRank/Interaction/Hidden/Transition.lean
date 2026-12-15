module
public import LogRank.Interaction.Hidden.Noise

/-!
# Entropy drop for a labelled transition

The initial state and next state may have different distributions.
All assumptions on rows are restricted to positive starting states.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A Ω G : Type} [Fintype A] [Fintype Ω] [Fintype G] [AddCommGroup G]
  {μ : Law A} {K : A → Law Ω} {X : A → G} {Y a b : Ω → G}
  {p q : Law G} {m : ℝ}

def risk (μ : Law A) (K : A → Law Ω) (Y : Ω → G) (ν : Law G) : ℝ :=
  μ.E fun w => info (K w) (channel ν Y)

lemma risk_nonneg (μ : Law A) (K : A → Law Ω) (Y : Ω → G) (ν : Law G) :
    0 ≤ risk μ K Y ν :=
  μ.E_nonneg fun _ => info_nonneg _ _

theorem potential_drop (hm : 1 ≤ m) (hq : ∀ z, 0 < q z → -log (q z) ≤ m)
    (h : ∀ t, 0 < μ t → Move p q (X t) (K t) Y a b) (ν : Law G) :
    36 * m * potential (μ.push X) (advance p q ν) + risk μ K Y ν ≤
    36 * m * potential ((μ.bind K).push Y) ν := by
  let r := (μ.bind K).bind (channel ν Y)
  let s := reference r q
  let L := channel (advance p q ν) X
  have hr (t : A) (ht : 0 < μ t) : ((K t).bind (channel ν Y)).AC r := by
    unfold r
    rw [Law.bind_assoc]
    exact ac_bind μ (fun z => (K z).bind (channel ν Y)) ht
  have hs : (μ.bind L).AC s := by
    intro y hy
    obtain ⟨t, ht, hc⟩ := (bind_pos_iff _ _ _).mp hy
    exact (h t ht).AC (hr t ht) y hc
  have hd := μ.E_mono fun t ht => (h t ht).drop hm hq (hr t ht)
  rw [E_add, E_mul_left, E_mul_left, ← E_bind] at hd
  rw [potential_eq, potential_eq]
  change 36 * m * μ.E (fun t => (L t).KL s) + risk μ K Y ν ≤
    36 * m * info (μ.bind K) (channel ν Y) at hd
  rw [KL_chain] at hd
  have hb := mul_nonneg (show 0 ≤ 36 * m by linarith) (KL_nonneg hs)
  change 36 * m * info μ L + risk μ K Y ν ≤ _
  unfold info at *
  linarith only [hd, hb]

open Heat

omit [Fintype G] [AddCommGroup G] in
lemma bind_posterior (μ : Law Ω) (X : Ω → G) : μ.bind (posterior μ X) = μ := by
  apply ext_E
  intro f
  rw [E_bind, E_posterior]

lemma posterior_move {μ : Law Ω} {X : Ω → G}
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = p)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = q) (t : Ω) (ht : 0 < μ t) :
    Move p q (X t) (posterior μ X t) Y a b := by
  refine ⟨ha t ht, hb t ht, ?_⟩
  intro w hw
  obtain ⟨hw, he⟩ := (posterior_pos_iff μ X ht w).mp hw
  rw [← he, hstep w hw]

theorem posterior_drop {μ : Law Ω} {X : Ω → G} (hm : 1 ≤ m)
    (hq : ∀ z, 0 < q z → -log (q z) ≤ m)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = p)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = q) (ν : Law G) :
    36 * m * potential (μ.push X) (advance p q ν) + risk μ (posterior μ X) Y ν ≤
    36 * m * potential (μ.push Y) ν := by
  have hi := potential_drop hm hq (posterior_move hstep ha hb) ν
  rwa [bind_posterior] at hi

end LogRank.Interaction.Hidden
