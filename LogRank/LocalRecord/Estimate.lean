module
public import LogRank.LocalRecord.Agreement

/-! The cost of completing a marked slot set two different ways. -/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical
open MonoidRows MonoidTest GroupEntropy CharacterMonoid CharacterMonoid.Key
open MarkedRows (graph record listed GoodBook marks_of_le)
open MarkedPoly (LocalData)
open scoped ComplexConjugate InnerProductSpace Matrix

variable {G A I : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  [Fintype I] [DecidableEq I] {μ : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {book : Finset (I × Key P) → Finset (Key P)}
open Stretched (sets mem_sets)

def goodPair (μ : Law (Key P)) (K : ℝ) (j : I) (u : Key P → G → ℂ) (D : ℕ)
    (book : Finset (I × Key P) → Finset (Key P)) (dec : Readout I P)
    (x y : Sample I (Key P)) : Prop :=
  accept μ K j u D book x ∧ accept μ K j u D book y ∧ ¬ extendsAt μ K j dec x y

theorem fixed_set (h : MarkedRows.Scale d D (Fintype.card I) K L) (j : I)
    (hc : GoodBook μ K L D book) (dec : Readout I P) (S : Finset I)
    (hs : (copies (draw μ I) (seen S)).prob
      (fun z => ¬ works S (fun a => a ≠ bad) (dec S) j z.1 z.2) ≤ 2 * K^(-(8:ℝ))) :
    (copies (draw μ I) (code μ K j D)).prob
      (fun z => positions μ K j z.1 = S ∧ goodPair μ K j u D book dec z.1 z.2) ≤ exp (-L) := by
  refine (comparison _ _ (seen S) book (exp_pos (-2*L)) hc.card _ _
    ?_).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
      (inv_nonneg.mpr (exp_pos _).le))).trans (adjusted_cost h))
  rintro ⟨x,y⟩ hxy ⟨rfl,hx,hy,hn⟩
  have he := (copies_pos _ _ hxy).2.2
  have hj := (accept_same hx hy he.symm).2.1
  refine ⟨hx.1,accept_seen hx,?_,hn⟩
  exact (show seen (positions μ K j x) y = seen (positions μ K j y) y by rw [hj]).trans
    ((accept_seen hy).symm.trans ((congrArg Prod.snd he).trans (accept_seen hx)))

theorem pair_bound (h : MarkedRows.Scale d D (Fintype.card I) K L) (j : I)
    (hc : GoodBook μ K L D book)
    (hd : Decoder μ K) (hg : RareBad μ K (fun a => a ≠ bad)) (u : Key P → G → ℂ) :
    ∃ dec, (copies (draw μ I) (code μ K j D)).prob
      (fun z => goodPair μ K j u D book dec z.1 z.2) ≤ exp (-L/2) := by
  choose dec hdec using (fun S : Finset I => works_often S h j hd hg)
  refine ⟨dec,?_⟩
  have ht (S : Finset I) (_ : S ∈ sets I D) := fixed_set (u := u) h j hc dec S (hdec S)
  refine (Law.prob_mono _ ?_).trans ((prob_union_le _ _ _ ht).trans ?_)
  · intro z hz
    exact ⟨_,(mem_sets _).mpr hz.1.2.2.degree,rfl,hz⟩
  refine (mul_le_mul_of_nonneg_right (MarkedRows.sets_card h) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [h.L1]

def correct (μ : Law (Key P)) (K : ℝ) (j : I) (u : Key P → G → ℂ) (D : ℕ)
    (book : Finset (I × Key P) → Finset (Key P)) (x y : Sample I (Key P)) : Prop :=
  accept μ K j u D book y ∧ code μ K j D x = code μ K j D y ∧
    ∀ g ω, (data μ K j y).test (u (x.2 j)) g ω = (data μ K j x).test (u (x.2 j)) g ω

theorem success (h : MarkedRows.Scale d D (Fintype.card I) K L) (j : I)
    (hp : Stretched.small μ K d) (hb : MonoidHeat.WeakBound μ K d)
    (hdec : Decoder μ K) (hg : RareBad μ K (fun a => a ≠ bad))
    (hu : ∀ a, Coeff (charVal a) (u a)) (hc : GoodBook μ K L D book) :
    (copies (draw μ I) (code μ K j D)).prob
      (fun z => ¬ correct μ K j u D book z.1 z.2) ≤ exp (-40*(D:ℝ)) := by
  let ν := draw μ I
  let F := code μ K j D
  obtain ⟨dec,hb'⟩ := pair_bound h j hc hdec hg u
  let P₀ x := ¬ accept μ K j u D book x
  let P₁ := goodPair μ K j u D book dec
  have h₀ := copies_or ν F (fun x _ => P₀ x)
  rw [copies_fst ν F P₀] at h₀
  have h₁ := copies_or ν F P₁
  refine (prob_mono_on _ ?_).trans ((prob_or _ _ _).trans ((add_le_add h₀ h₁).trans ?_))
  · rintro ⟨x,y⟩ hxy hn
    apply or_iff_not_imp_left.mpr
    intro ht
    have hx : accept μ K j u D book x := not_not.mp (fun h => ht (Or.inl h))
    have hy : accept μ K j u D book y := not_not.mp (fun h => ht (Or.inr h))
    by_contra! hs
    have hw : extendsAt μ K j dec x y := by_contra fun h => hs.1 ⟨hx,hy,h⟩
    have hw' : extendsAt μ K j dec y x := by_contra fun h => hs.2 ⟨hy,hx,h⟩
    have he := (copies_pos _ _ hxy).2.2.symm
    apply hn
    refine ⟨hy,he,fun g ω => ?_⟩
    have ht' := (agreement hx hy he hw hw' g ω).symm
    rwa [← (accept_same hx hy he).1] at ht'
  · have hu' : ν.prob P₀ ≤ exp (-L/5) := accept_often j h hp hb hdec hg hu hc
    have hu'' : (copies ν F).prob (fun z => P₁ z.1 z.2) ≤ exp (-L/2) := hb'
    have hi : exp (-L/2) ≤ exp (-L/5) := exp_le_exp.mpr (by linarith only [h.L1])
    have hj : 4 * exp (-L/5) ≤ exp (-40*(D:ℝ)) := absorb_exp (by linarith only [h.L1,h.priceD])
    linarith only [hu',hu'',hi,hj]

end LogRank.LocalRecord
