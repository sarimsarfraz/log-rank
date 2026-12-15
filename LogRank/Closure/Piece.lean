module
public import LogRank.Closure.Maximal

/-!
# A common total label in place of an indecomposable partition

For a fixed total Z, a piece on J has a certificate and a complementary
function on Jᶜ summing with it to Z. This relation persists under restriction.
Two pieces on the same J agree on a positive refinement. Two pieces on
disjoint sets give a common remainder on the complement of their union.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset
namespace LogRank.Closure

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]

structure Piece (E : Event X I) (Z : Label X I) (J : Finset I) (g : Label X I) : Prop where
  valid : Valid E g
  coords : OnCoords g J
  rest : ∃ r, OnCoords r Jᶜ ∧ Agrees E Z (g + r)

variable {E F H : Event X I} {g h Z : Label X I} {J K L : Finset I}

lemma Piece.shrink (hg : Piece E Z J g) (hf : Refines F E) : Piece F Z J g := by
  obtain ⟨r, hr, he⟩ := hg.rest
  exact ⟨hg.valid.shrink hf, hg.coords, r, hr, he.shrink hf⟩

lemma Valid.equal_of_constant_diff (hg : Valid E g) (hh : Valid E h) (he : Large E)
    {t : Label X I} (ht : OnCoords t ∅) (hd : Agrees E (g-h) t) :
    Agrees E g h := by
  obtain ⟨m,C,hC,hg⟩ := hg
  obtain ⟨n,D,hD,hh⟩ := hh
  obtain ⟨c,hc,_,hE⟩ := he
  filter_upwards [hg,hh,hE,ht,hd,eventually_large_K X ((C^2+D^2)/c)]
    with i h₁ h₂ h₃ h₄ h₅ h₆ x hx
  by_contra hne
  have hk : 0 < (X.atIndex i).K := by
    linarith [(X.atIndex i).scale, Nat.cast_nonneg (α := ℝ) i]
  have ht' (y) (hy : E i y) : g i y - h i y = g i x - h i x :=
    (h₅ y hy).trans ((h₄ y x (by simp)).trans (h₅ x hx).symm)
  have hbd := offset_theorem _ _ _ _ _ _ _ _ _ _ _ _ (X.atIndex i).law
    (X.atIndex i).supp hk (X.atIndex i).flat hC hD h₁ h₂ _ (sub_ne_zero.mpr hne) ht'
  have hu := (le_div_iff₀ hk).mp (h₃.trans hbd)
  linarith [(div_lt_iff₀ hc).mp h₆]

lemma Piece.unique (hg : Piece E Z J g) (hh : Piece E Z J h) (he : Large E) :
    ∃ F, Large F ∧ Refines F E ∧ Agrees F g h := by
  obtain ⟨r,hr,hg'⟩ := hg.rest
  obtain ⟨s,hs,hh'⟩ := hh.rest
  have heq : Agrees E (g-h) (s-r) := by
    filter_upwards [hg',hh'] with i h₁ h₂ x hx
    have ht : g i x + r i x = h i x + s i x := (h₁ x hx).symm.trans (h₂ x hx)
    change g i x - h i x = s i x - r i x
    exact sub_eq_sub_iff_add_eq_add.mpr (ht.trans (add_comm _ _))
  obtain ⟨F,hf,hF,hsub,ht,he'⟩ := intersect he (hg.coords.sub hh.coords) (hs.sub hr) heq
  rw [inter_compl] at ht
  exact ⟨F, hF, hsub, (hg.valid.shrink hsub).equal_of_constant_diff
    (hh.valid.shrink hsub) hF ht he'⟩

lemma Piece.remainder (hg : Piece E Z J g) (hh : Piece E Z K h)
    (hd : Disjoint J K) (he : Large E) :
    ∃ (F : Event X I) (r : Label X I), Large F ∧ Refines F E ∧
      OnCoords r (J ∪ K)ᶜ ∧ Agrees F Z (g + h + r) := by
  obtain ⟨r,hr,hg'⟩ := hg.rest
  obtain ⟨s,hs,hh'⟩ := hh.rest
  have hr' : OnCoords (r - h) Jᶜ :=
    hr.sub (hh.coords.mono fun _ hk => mem_compl.mpr fun hj => disjoint_left.mp hd hj hk)
  have hs' : OnCoords (s - g) Kᶜ :=
    hs.sub (hg.coords.mono fun _ hj => mem_compl.mpr (disjoint_left.mp hd hj))
  have heq : Agrees E (r-h) (s-g) := by
    filter_upwards [hg',hh'] with i h₁ h₂ x hx
    have ht : g i x + r i x = h i x + s i x := (h₁ x hx).symm.trans (h₂ x hx)
    change r i x - h i x = s i x - g i x
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans (ht.trans (add_comm _ _)))
  obtain ⟨F,t,hF,hsub,ht,he'⟩ := intersect he hr' hs' heq
  refine ⟨F, t, hF, hsub, by rwa [compl_union], ?_⟩
  filter_upwards [hg'.shrink hsub,he'] with i h₁ h₂ x hx
  simp only [Pi.add_apply, h₁ x hx, ← show r i x - h i x = t i x from h₂ x hx]
  abel

end LogRank.Closure
