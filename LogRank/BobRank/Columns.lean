module
public import LogRank.BobRank.Rows

/-!
# Columns with private outputs

For a given column choose a row basis of the matrix of differences,
restricted to the pairs on which that column vanishes. The basis
determines its whole equality partition on the surviving rows.
Bob can therefore simulate a representative and decode its output
privately. The real values themselves are never sent.
-/

@[expose] public section
noncomputable section
namespace LogRank.Ordered.Rank
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {f : X → Y → ℝ}
  {S U : Finset X} {T W : Finset Y} {a d r n : ℕ}


lemma pack (hu : U ⊆ S) (hc : U.card ≤ r) :
    ∃ q : Fin r → Option S, ∀ x : S, x.val ∈ U ↔ ∃ i, q i = some x := by
  have hh : Fintype.card U ≤ Fintype.card (Fin r) := by simpa using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  let q (i : Fin r) := if h : ∃ z, e z = i then
    some (⟨h.choose.val,hu h.choose.property⟩ : S) else none
  refine ⟨q,fun x => ⟨fun hx => ?_,?_⟩⟩
  · let z : U := ⟨x.val,hx⟩
    refine ⟨e z,?_⟩
    have h : ∃ u, e u = e z := ⟨z,rfl⟩
    unfold q
    rw [dite_eq_left h]
    exact congrArg some (Subtype.ext (congrArg (fun v : U => v.val) (e.injective h.choose_spec)))
  rintro ⟨i,h⟩
  unfold q at h
  split at h
  · rename_i hi
    rw [← Option.some.inj h]
    exact hi.choose.property
  contradiction

def diff (f : X → Y → ℝ) : Matrix (X × X) Y ℝ :=
  Matrix.of fun p y => f p.1 y - f p.2 y

lemma diff_rank (f : X → Y → ℝ) (S : Finset X) (T : Finset Y) :
    rankOn (diff f) (S ×ˢ S) T ≤ rk f S T := by
  obtain ⟨J,_,hc,hs⟩ := basis_exists (Matrix.of f)ᵀ T S
  rw [rankOn_transpose] at hc
  have hh : Spans (diff f)ᵀ T (S ×ˢ S) J := by
    intro y hy
    obtain ⟨c,h⟩ := hs y hy
    refine ⟨c,fun p hp => ?_⟩
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    change f p.1 y - f p.2 y = ∑ j ∈ J, c j * (f p.1 j - f p.2 j)
    simp only [Matrix.transpose_apply,Matrix.of_apply] at h
    simp only [h _ hu,h _ hv,mul_sub,sum_sub_distrib]
  rw [← rankOn_transpose]
  exact hh.le_card.trans_eq hc

def zeros (f : X → Y → ℝ) (S : Finset X) (y : Y) :=
  (S ×ˢ S).filter (fun p => diff f p y = 0)

lemma column_codes (hr : rk f S T ≤ r) :
    ∃ q : Y → Fin r → Option (S ×ˢ S : Finset (X × X)),
      ∀ y ∈ T, ∀ z ∈ T, q y = q z →
        ∀ x ∈ S, ∀ x' ∈ S, f x y = f x' y → f x z = f x' z := by
  choose B hb hc hs using fun y => basis_exists (diff f) (zeros f S y) T
  have hh (y : Y) : zeros f S y ⊆ S ×ˢ S := filter_subset _ _
  have hd (y : Y) : (B y).card ≤ r :=
    (hc y).le.trans ((rankOn_mono _ (hh y) Subset.rfl).trans ((diff_rank _ _ _).trans hr))
  choose q hq using fun y => pack ((hb y).trans (hh y)) (hd y)
  refine ⟨q,fun y _ z hz he x hx x' hx' he' => ?_⟩
  have hD : (x,x') ∈ zeros f S y := mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hx'⟩,sub_eq_zero.mpr he'⟩
  obtain ⟨c,hc⟩ := hs y (x,x') hD
  change f x z = f x' z
  apply sub_eq_zero.mp
  change diff f (x,x') z = 0
  rw [hc z hz]
  apply sum_eq_zero
  intro p hp
  let i : (S ×ˢ S : Finset (X × X)) := ⟨p,hh _ (hb y hp)⟩
  have hm := (hq y i).mp hp
  rw [he] at hm
  exact mul_eq_zero_of_right _ (mem_filter.mp (hb z ((hq z i).mpr hm))).2

lemma compress_columns (hr : rk f S T ≤ r) :
    ∃ W ⊆ T, W.card ≤ (S.card * S.card + 1)^r ∧ ∃ (v : Y → Y) (decode : ℝ → Y → ℝ),
      (∀ y ∈ T, v y ∈ W) ∧ ∀ x ∈ S, ∀ y ∈ T, decode (f x (v y)) y = f x y := by
  obtain ⟨q,hq⟩ := column_codes hr
  obtain ⟨W,hw,hc,_,v,hv,he⟩ := representatives T q
  let decode (b : ℝ) (y : Y) := if h : ∃ x ∈ S, f x (v y) = b then f h.choose y else 0
  refine ⟨W,hw,?_,v,decode,hv,fun x hx y hy => ?_⟩
  · rw [hc]
    refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,card_product]
  have hh : ∃ z ∈ S, f z (v y) = f x (v y) := ⟨x,hx,rfl⟩
  unfold decode
  rw [dite_eq_left hh]
  exact hq _ (hw (hv y hy)) _ hy (he y hy) _ hh.choose_spec.1 _ hx hh.choose_spec.2

end LogRank.Ordered.Rank
