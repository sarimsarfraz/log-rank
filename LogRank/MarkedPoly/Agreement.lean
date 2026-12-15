module

public import LogRank.MarkedPoly.Matrix
public import LogRank.MarkedRows.Duplication

/-!
# Joint tests agree with products of localized tests
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {μ : Law (Key P)} {K L : ℝ} {d D : ℕ} {u : Key P → G → ℂ}

open MonoidRows

variable {B : Key P → Finset (Key P × Key P)}
  {book : Finset (I × Key P) → Finset (Key P)}
  {ready : MarkedRows.Record I (Key P) → Prop}
  {localData : MarkedRows.Record I (Key P) → LocalData P I}

namespace MatrixRows

open SolvableSquare (rest_pair rem_swap remainder total_pair)

variable (E : Scene μ K L D book)
  {dec : Key P → Key P → Key P} {t : Pair I (Key P)}

def Agrees (μ : Law (Key P)) (u : Key P → G → ℂ) (K : ℝ) (D : ℕ)
    (ready : MarkedRows.Record I (Key P) → Prop)
    (localData : MarkedRows.Record I (Key P) → LocalData P I)
    (j : I) (t : Pair I (Key P)) : Prop :=
  let r := MarkedRows.record μ K D t j
  ready r ∧ ∀ g ω, (localData r).test (u r.1) g ω =
    MonoidTest.test P (row t.1) (J μ K t.1 (t.2 j)) ω
      (MonoidTest.shift g (u (t.2 j)) * charVal (rest t.2 j))

theorem compatible_of (hu : ∀ a, Coeff (charVal a) (u a))
    (ht : 0 < draw μ I t) (ha : E.accurate t)
    (hj : Agrees μ u K D ready localData E.j t) (hk : Agrees μ u K D ready localData E.k t)
    (h₁ : Usable μ K (fun x => x ≠ bad) dec E.j t)
    (h₂ : Usable μ K (fun x => x ≠ bad) dec E.k t) :
    E.compatible ready (single u localData) (joint E u) t := by
  have hjk := E.balance.distinct
  have hs := (coupling μ I).same t ht
  have hq := hs.trans (total_pair hjk t.2)
  have hw := rest_pair hjk t.2
  have hw' := (rest_pair hjk.symm t.2).trans
    (congrArg (t.2 E.j + ·) (rem_swap E.k E.j t.2))
  refine ⟨hj.1,hk.1,?_⟩
  rw [joint,(current E t).mixed_eval h₁.1]
  funext ⟨g,ω⟩
  have hf : Coeff (charVal (t.2 E.j)) (MonoidTest.shift g (u (t.2 E.j))) := (hu _).shift g
  have hf' : Coeff (charVal (t.2 E.k)) (MonoidTest.shift g (u (t.2 E.k))) := (hu _).shift g
  have hz := usable_support (fun _ h => h) hs h₁ hf
  have hz' := usable_support (fun _ h => h) hs h₂ hf'
  rw [h₁.2.1,hw] at hz
  rw [h₂.2.1,hw'] at hz'
  have he := test_key_product h₁.1 ha.1.2.2.1 hq hf hf' hz hz' ω
  rw [Pi.mul_apply]
  refine (congrArg₂ (· * ·) (hj.2 g ω) (hk.2 g ω)).trans ?_
  rw [hw,hw',he,← ha.1.2.2.2]
  rfl

theorem matching_bound (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hdec : Decoder μ K) (hg : RareBad μ K (fun a => a ≠ bad))
    (hu : ∀ a, Coeff (charVal a) (u a)) (hl : Localization μ u K D book ready localData) :
    (draw μ I).prob (fun t => E.accurate t ∧
      ¬ E.compatible ready (single u localData) (joint E u) t) ≤ exp (-30*(D:ℝ)) := by
  obtain ⟨dec,hd⟩ := MarkedRows.exists_usable h hdec hg
  have h₁ := (Stretched.prob_or _ _ _).trans (add_le_add (hl.match_prob E.j) (hl.match_prob E.k))
  have h₂ := (Stretched.prob_or _ _ _).trans (add_le_add (hd E.j) (hd E.k))
  have hh := (Stretched.prob_or _ _ _).trans (add_le_add h₁ h₂)
  refine le_trans ?_ (hh.trans ?_)
  · refine Stretched.prob_mono_on _ fun t ht hn => ?_
    by_contra! hno
    exact hn.2 (compatible_of E hu ht hn.1 hno.1.1 hno.1.2 hno.2.1 hno.2.2)
  have hk : K ^ (-(5:ℝ)) ≤ exp (-40*(D:ℝ)) := by
    rw [rpow_def_of_pos h.Kpos,exp_le_exp]
    linarith only [h.hK,h.D2,h.D1]
  have hs : 4 * exp (-40*(D:ℝ)) ≤ exp (-30*D) :=
    Stretched.absorb_exp (by linarith only [h.D1])
  linarith only [hk,hs]

end MatrixRows

end LogRank.MarkedPoly
