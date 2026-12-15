module

public import LogRank.ScaleAffine.Change
public import LogRank.ScaleAffine.Count

/-!
# Covariance determines the mixed affine pairing
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {D V W Z U U' I J : Type} [Fintype U] [Fintype U']
  {S T : Slopes U V} {S' T' : Slopes U' V} {f : I → Tag D V} {g : J → Tag D V}

def Links (S T : Slopes U V) (S' T' : Slopes U' V)
    (f : I → Tag D V) (g : J → Tag D V) : Prop :=
  ∀ i j, link S T (f i) (g j) = link S' T' (f i) (g j)

lemma Links.flip (h : Links S T S' T' f g) : Links T S T' S' g f := by
  intro j i
  rw [link_flip S T,link_flip S' T',h]

lemma Links.replace [DecidableEq I] (h : Links S T S' T' f g) (i : I)
    {s : Tag D V} (hs : ¬ s.random) : Links S T S' T' (update f i s) g := by
  intro k j
  by_cases he : k = i
  · subst k
    rw [update_self,link_passive S T hs,link_passive S' T' hs]
  rw [update_of_ne he,h]

lemma Tag.plain_random {s : Tag D V} (hs : s.random) :
    s.plain = .G := by cases s <;> simp_all [Tag.random,Tag.plain]

variable [Fintype W] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype Z]
  {P : Formal D V W Z} {b : ℝ} {A : Matrix (J → Z) (I → Z) ℝ}

lemma pairing_passive (P : Formal D V W Z) (b : ℝ) (S T : Slopes U V)
    (A : Matrix (J → Z) (I → Z) ℝ) (hf : ∀ i, ¬ (f i).random) (hg : ∀ j, ¬ (g j).random) :
    pairing P b S T A f g =
      predicted P A (Tag.plain ∘ f) (Tag.plain ∘ g) := by
  have he (R : Slopes U V) {s : Tag D V} (hs : ¬ s.random) :
      paint P b R s = fun z => rename Sum.inl (P.eval s.plain z) :=
    funext (paint_plain P b R hs)
  have h₁ : paint P b S ∘ f = (fun i z => rename Sum.inl (P.eval (f i).plain z)) :=
    funext fun i => he _ (hf i)
  have h₂ : paint P b T ∘ g = (fun j z => rename Sum.inl (P.eval (g j).plain z)) :=
    funext fun j => he _ (hg j)
  rw [pairing,h₁,h₂,test_rename]
  rfl

def ComparableAt (P : Formal D V W Z) (b : ℝ) (U U' : Type) [Fintype U] [Fintype U']
    (n : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {S T : Slopes U V} {S' T' : Slopes U' V}
    {f : I → Tag D V} {g : J → Tag D V},
    tally Tag.random f + tally Tag.random g ≤ n →
    Links S T S' T' f g → ∀ A, pairing P b S T A f g = pairing P b S' T' A f g

variable [Fintype V]

lemma compare_step {n : ℕ} (ih : ∀ m < n, ComparableAt P b U U' m)
    (hn : tally Tag.random f + tally Tag.random g ≤ n)
    (h : Links S T S' T' f g) (A : Matrix (J → Z) (I → Z) ℝ)
    {i : I} (hi : (f i).random) :
    pairing P b S T A f g = pairing P b S' T' A f g := by
  have ht : (f i).plain = (Tag.base : Tag D V).plain := Tag.plain_random hi
  have hb : ¬ (Tag.base : Tag D V).random := id
  have hk (x : V → ℝ) : ¬ (Tag.fixed x : Tag D V).random := id
  have h₁ := tally_update_lt hi hb
  have eq := ih _ ((Nat.add_lt_add_right h₁ (tally Tag.random g)).trans_le hn)
    (f := update f i .base) (g := g) le_rfl (h.replace i hb) A
  suffices pairing P b S T A f g - pairing P b S T A (update f i .base) g =
      pairing P b S' T' A f g - pairing P b S' T' A (update f i .base) g by
    rwa [eq,sub_left_inj] at this
  rw [pairing_change P b S T f g A i .base ht,pairing_change P b S' T' f g A i .base ht]
  apply congrArg (b^2 * ·)
  refine sum_congr rfl fun j _ => ?_
  have hk' : kernel P b S T A f g i j = kernel P b S' T' A f g i j := by
    funext x y
    have hl := tally_update_lt hi (hk x)
    have hr := tally_update_le (hk y) g j
    exact ih _ ((Nat.add_lt_add_of_lt_of_le hl hr).trans_le hn)
      (f := update f i (.fixed x)) (g := update g j (.fixed y)) le_rfl
      (((h.replace i (hk x)).flip.replace j (hk y)).flip) A
  rw [hk',h i j,link_passive S T hb,link_passive S' T' hb]

theorem compare_all (P : Formal D V W Z) (b : ℝ) (U U' : Type)
    [Fintype U] [Fintype U'] (n : ℕ) : ComparableAt P b U U' n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I J _ _ _ _ S T S' T' f g hn h A
    by_cases hf : ∃ i, (f i).random
    · obtain ⟨_,hi⟩ := hf
      exact compare_step ih hn h A hi
    by_cases hg : ∃ j, (g j).random
    · obtain ⟨_,hj⟩ := hg
      rw [← pairing_flip,← pairing_flip P b S' T']
      exact compare_step ih ((Nat.add_comm _ _).trans_le hn) h.flip Aᵀ hj
    push Not at hf hg
    rw [pairing_passive P b S T A hf hg,pairing_passive P b S' T' A hf hg]

theorem Links.pairing_eq (h : Links S T S' T' f g) (P : Formal D V W Z) (b : ℝ)
    (A : Matrix (J → Z) (I → Z) ℝ) :
    pairing P b S T A f g = pairing P b S' T' A f g :=
  compare_all P b U U' _ le_rfl h A

#print axioms Links.pairing_eq

end LogRank.ScaleAffine
