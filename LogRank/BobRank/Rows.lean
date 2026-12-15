module
public import LogRank.OrderedSpec
public import LogRank.Fractional.Completion.Pivot

/-!
# Counting rows using the hereditary rectangle hypothesis

On a single column, retain one row for each distinct value.
A column-constant subrectangle can use only one retained row,
so the hypothesis gives at most 2^a values per column. A column
basis suffices to distinguish all rows.
-/

@[expose] public section
noncomputable section
namespace LogRank.Ordered.Rank
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {f : X → Y → ℝ}
  {S U : Finset X} {T W : Finset Y} {a d r n : ℕ}


def rk (f : X → Y → ℝ) (S : Finset X) (T : Finset Y) : ℕ :=
  rankOn (Matrix.of f) S T

lemma rk_mono (hu : U ⊆ S) (hw : W ⊆ T) : rk f U W ≤ rk f S T :=
  rankOn_mono _ hu hw

lemma hereditary (hh : Hereditary f S T a) (hu : U ⊆ S) (hw : W ⊆ T) :
    Hereditary f U W a := fun _ hs _ ht => hh _ (hs.trans hu) _ (ht.trans hw)

lemma representatives {I : Type} (S : Finset X) (q : X → I) :
    ∃ U ⊆ S, U.card = (S.image q).card ∧ Set.InjOn q U ∧
      ∃ u : X → X, (∀ x ∈ S, u x ∈ U) ∧ ∀ x ∈ S, q (u x) = q x := by
  let J := S.image q
  have hex (i : J) : ∃ x ∈ S, q x = i.val := mem_image.mp i.property
  choose p hp he using hex
  let U := univ.image p
  let u (x : X) := if h : x ∈ S then p ⟨q x,mem_image_of_mem q h⟩ else x
  have hv (x : X) (hx : x ∈ S) : u x = p ⟨q x,mem_image_of_mem q hx⟩ := by simp [u,hx]
  have hi : Function.Injective p := fun i j h =>
    Subtype.ext ((he i).symm.trans ((congrArg q h).trans (he j)))
  refine ⟨U,?_,?_,?_,u,fun x hx => ?_,fun x hx => ?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hp i
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg p (Subtype.ext ((he i).symm.trans (h.trans (he j))))
  · rw [hv x hx]
    exact mem_image_of_mem p (mem_univ _)
  rw [hv x hx]
  exact he _

lemma values (hh : Hereditary f S T a) (y : Y) (hy : y ∈ T) :
    (S.image fun x => f x y).card ≤ 2^a := by
  obtain ⟨U,hu,hc,hi,_⟩ := representatives S (fun x => f x y)
  rw [← hc]
  by_cases hn : U.Nonempty
  · obtain ⟨A,ha,B,hb,hl,v,hv⟩ :=
      hh U hu {y} (singleton_subset_iff.mpr hy) hn (singleton_nonempty _)
    unfold Large at hl
    rw [card_singleton,mul_one] at hl
    have hB : y ∈ B := by
      by_contra h
      have hem : B = ∅ := eq_empty_iff_forall_notMem.mpr fun b h' =>
        h ((mem_singleton.mp (hb h')) ▸ h')
      rw [hem,card_empty,mul_zero,mul_zero] at hl
      exact (card_pos.mpr hn).not_ge hl
    have hA : A.card ≤ 1 := card_le_one.mpr fun x hx x' hx' =>
      hi (ha hx) (ha hx') ((hv x hx y hB).trans (hv x' hx' y hB).symm)
    have hB' := card_le_card hb
    rw [card_singleton] at hB'
    exact hl.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hB')).trans_eq (by simp))
  exact (Nat.eq_zero_of_not_pos (mt card_pos.mp hn)).le.trans (Nat.zero_le _)

lemma row_codes (hh : Hereditary f S T a) (hr : rk f S T ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (q : X → I), Fintype.card I ≤ 2^(a*r) ∧
      ∀ x ∈ S, ∀ x' ∈ S, q x = q x' → ∀ y ∈ T, f x y = f x' y := by
  let M := Matrix.of f
  obtain ⟨J,hj,hc,hs⟩ := basis_exists Mᵀ T S
  rw [rankOn_transpose] at hc
  let V (j : J) := S.image fun x => f x j.val
  have hv (j : J) : Fintype.card (V j) ≤ Fintype.card (Fin (2^a)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact values hh j.val (hj j.property)
  let e (j : J) := Classical.choice (Function.Embedding.nonempty_of_card_le (hv j))
  let q (x : X) (j : J) := if h : x ∈ S then e j ⟨f x j.val,mem_image_of_mem _ h⟩
    else (⟨0,by positivity⟩ : Fin (2^a))
  refine ⟨J → Fin (2^a),inferInstance,q,?_,fun x hx x' hx' h y hy => ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hc,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr)
  have he (j : J) : f x j.val = f x' j.val := by
    have hu := congrFun h j
    simp only [q,dite_eq_left hx,dite_eq_left hx'] at hu
    exact congrArg Subtype.val ((e j).injective hu)
  obtain ⟨c,hc'⟩ := hs y hy
  change Mᵀ y x = Mᵀ y x'
  rw [hc' x hx,hc' x' hx']
  exact sum_congr rfl fun j hj => congrArg (fun b => c j * b) (he ⟨j,hj⟩)

lemma compress_rows (hh : Hereditary f S T a) (hr : rk f S T ≤ r) :
    ∃ U ⊆ S, U.card ≤ 2^(a*r) ∧ ∃ u : X → X,
      (∀ x ∈ S, u x ∈ U) ∧ ∀ x ∈ S, ∀ y ∈ T, f (u x) y = f x y := by
  obtain ⟨I,_,q,hc,hq⟩ := row_codes hh hr
  obtain ⟨U,hu,hn,_,u,hum,hue⟩ := representatives S q
  exact ⟨U,hu,hn.le.trans ((card_le_univ _).trans hc),u,hum,
    fun x hx => hq _ (hu (hum x hx)) _ hx (hue x hx)⟩

end LogRank.Ordered.Rank
