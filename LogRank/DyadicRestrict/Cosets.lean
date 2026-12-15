module
public import LogRank.DyadicRestrict.Descent
public import LogRank.DyadicRestrict.Charge
public import LogRank.DyadicRestrict.Spectrum
public import LogRank.DyadicNoise.Minimum

/-!
# Affine restrictions realize the quotient gain on average
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Park
variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → Bool}

/-- The evaluations of a point against the group of spectral queries. -/
def answers (U : AddSubgroup (freq f)) : G →+ AddChar U ℂ :=
  (res U).comp ((res (freq f)).comp AddChar.doubleDualEmb)

theorem answers_surjective (U : AddSubgroup (freq f)) : Function.Surjective (answers U) :=
  (res_surjective _).comp ((res_surjective _).comp AddChar.doubleDualEmb_bijective.surjective)

/-- Direction of a fiber of the query map. -/
def perp (U : AddSubgroup (freq f)) : AddSubgroup G := (answers U).ker

theorem perp_card (U : AddSubgroup (freq f)) :
    Nat.card G = Nat.card U * Nat.card (perp U) := by
  rw [(perp U).card_eq_card_quotient_mul_card_addSubgroup]
  have he : Nat.card (G ⧸ perp U) = Nat.card (AddChar U ℂ) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (answers U)
      (answers_surjective U)).toEquiv
  rw [he]
  simp only [Nat.card_eq_fintype_card,AddChar.card_eq]

theorem perp_codim (U : AddSubgroup (freq f)) :
    log (Nat.card G:ℝ) - log (Nat.card (perp U):ℝ) = size U := by
  have hu : 0 < Nat.card U := Nat.card_pos
  have hh : 0 < Nat.card (perp U) := Nat.card_pos
  rw [perp_card U,Nat.cast_mul,log_mul (by positivity) (by positivity),add_sub_cancel_right]
  rfl

theorem restrict_kernel (U : AddSubgroup (freq f)) :
    U ≤ ((res (perp U)).comp (freq f).subtype).ker := by
  intro a ha
  rw [AddMonoidHom.mem_ker]
  ext x
  have hx : answers U x.val = 0 := x.property
  exact congrArg (fun χ : AddChar U ℂ => χ ⟨a,ha⟩) hx

def restrictMap (U : AddSubgroup (freq f)) :
    (freq f ⧸ U) →+ AddChar (perp U) ℂ :=
  QuotientAddGroup.lift _ _ (restrict_kernel U)

lemma restrictMap_apply (U : AddSubgroup (freq f)) (a : freq f) :
    restrictMap U (QuotientAddGroup.mk' U a) = res (perp U) a.val := rfl

lemma freq_slice_le (U : AddSubgroup (freq f)) (x : G) :
    freq (slice f (perp U) x) ≤ (restrictMap U).range := by
  rw [freq, AddSubgroup.closure_le]
  intro b hb
  obtain ⟨s,hs,rfl⟩ := mem_image.mp (support_slice _ _ _ hb)
  exact ⟨QuotientAddGroup.mk' U ⟨s,mem_freq hs⟩,rfl⟩

lemma slice_class_mean (U : AddSubgroup (freq f)) (g : AddChar (perp U) ℂ → ℝ) :
    (uniform G).E (fun x => (spectrum (slice f (perp U) x)).E (fun b => g b.val)) =
      (proj U (spectrum f)).E (fun a => g (restrictMap U a)) := by
  rw [mean_slice,proj,E_push]
  rfl

variable {w : Law (freq f)} {N T : ℕ} {ε : ℝ}

theorem slice_trials (hG : ∀ x : G, x+x = 0) (U : AddSubgroup (freq f))
    (hw : ∀ a, 0 < w a) (N T : ℕ) (he : 0 ≤ ε) :
    ∃ v : ∀ x, Law (freq (slice f (perp U) x)), (∀ x b, 0 < v x b) ∧
      (uniform G).E (fun x => potential (spectrum (slice f (perp U) x)) (v x) N T ε) ≤
        potential (proj U (spectrum f)) (proj U w) N T ε :=
  projected_trials (uniform G) (char_binary (subgroup_binary hG (perp U))) (restrictMap U)
    _ (freq_slice_le U) (proj U (spectrum f)) _ (slice_class_mean U)
    (push_pos _ (QuotientAddGroup.mk'_surjective U) hw) N T he

theorem slice_minima (hG : ∀ x : G, x+x = 0) (U : AddSubgroup (freq f))
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) (T : ℕ) (he : 0 ≤ ε) :
    ∃ v : ∀ x, Law (freq (slice f (perp U) x)),
      (∀ x, Minimum (spectrum (slice f (perp U) x)) (v x) N T ε) ∧
      (uniform G).E (fun x => potential (spectrum (slice f (perp U) x)) (v x) N T ε) ≤
        potential (proj U (spectrum f)) (proj U w) N T ε := by
  obtain ⟨u,hu,he'⟩ := slice_trials hG U hw N T he
  choose v hv using fun x => exists_minimum (T := T)
    (generates_spectrum (slice f (perp U) x)) hn he
  exact ⟨v,hv,le_trans ((uniform G).E_mono fun x _ => (hv x).le (u x) (hu x)) he'⟩

/-- The full average gain, before choosing a particular affine coset. -/
theorem average_gain (hG : ∀ x : G, x+x = 0) (U : AddSubgroup (freq f))
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) (T : ℕ) (he : 0 ≤ ε) :
    ∃ v : ∀ x, Law (freq (slice f (perp U) x)),
      (∀ x, Minimum (spectrum (slice f (perp U) x)) (v x) N T ε) ∧
      ε / 2 * Park.hidden (w.walk (topTime N)) U +
        ε / (2 * (T:ℝ)) * Park.hidden ((w.walk (topTime N)).walk T) U +
        charge U (spectrum f) w N ≤ potential (spectrum f) w N T ε -
        (uniform G).E (fun x => potential (spectrum (slice f (perp U) x)) (v x) N T ε) := by
  obtain ⟨v,hv,hm⟩ := slice_minima hG U hw hn T he
  exact ⟨v,hv,(quotient_charge _ _ _ _ _ _).trans (sub_le_sub_left hm _)⟩

theorem good_coset (hG : ∀ x : G, x+x = 0) (U : AddSubgroup (freq f))
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) (T : ℕ) (he : 0 ≤ ε) :
    ∃ (x : G) (v : Law (freq (slice f (perp U) x))),
      Minimum (spectrum (slice f (perp U) x)) v N T ε ∧
      potential (spectrum (slice f (perp U) x)) v N T ε ≤
        potential (proj U (spectrum f)) (proj U w) N T ε := by
  obtain ⟨v,hv,hm⟩ := slice_minima hG U hw hn T he
  let F x := potential (spectrum (slice f (perp U) x)) (v x) N T ε
  obtain ⟨x,_,hx⟩ := exists_min_image univ F univ_nonempty
  exact ⟨x,v x,hv x,le_trans ((uniform G).le_E_of_forall_le fun y _ => hx y (mem_univ y)) hm⟩

end LogRank.Dyadic
