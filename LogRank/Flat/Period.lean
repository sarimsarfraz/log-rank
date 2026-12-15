module
public import LogRank.Flat.Rank

/-!
# Finite periods from a finite translation rank

A basis made out of translates gives a separating family of evaluation
points of the same size. This bounds the *order* of the quotient by
periods, with no loss in the real rank of its addition matrix.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module Submodule
open scoped Classical

variable {G : Type} [AddCommGroup G] {f : G → ℝ} {r : ℕ}

def periods (f : G → ℝ) : AddSubgroup G where
  carrier := {a | ∀ z, f (a+z) = f z}
  zero_mem' z := by rw [zero_add]
  add_mem' {a b} ha hb z := by rw [add_assoc,ha,hb]
  neg_mem' {a} ha z := by simpa only [add_neg_cancel_left] using (ha (-a+z)).symm

lemma same_period (a b : G) :
    QuotientAddGroup.mk' (periods f) a = QuotientAddGroup.mk' (periods f) b ↔
      ∀ z, f (a+z) = f (b+z) := by
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_iff_sub_mem]
  change (∀ z, f (a-b+z) = f z) ↔ _
  constructor
  · intro h z
    convert h (b+z) using 2
    abel
  · intro h z
    convert h (z-b) using 2 <;> abel

theorem RankLE.separating (h : RankLE f r) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → G), Fintype.card ι ≤ r ∧
      ∀ a b : G, (∀ i, f (a+s i) = f (b+s i)) → ∀ z, f (a+z) = f (b+z) := by
  obtain ⟨ι,s,_,hs,hi⟩ := exists_linearIndependent' ℝ (translate f)
  change span ℝ (Set.range (translate f ∘ s)) = hull f at hs
  let hm : Module.Finite ℝ (span ℝ (Set.range (translate f ∘ s))) := hs.symm ▸ h.1
  let b := Basis.span hi
  let : Finite ι := b.linearIndependent.finite
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨ι,inferInstance,s,?_,?_⟩
  · rw [← finrank_eq_card_basis b,hs]
    exact h.2
  intro x y he z
  let ev := LinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ)
  have hl : hull f ≤ (ev x).eqLocus (ev y) := by
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (s i+x) = f (s i+y)
    rw [add_comm _ x,add_comm _ y,he]
  have hz : f (z+x) = f (z+y) := hl (translate_mem f z)
  rwa [add_comm _ x,add_comm _ y] at hz

private def bit (x : ℝ) : Bool := decide (x = 1)

private lemma sign_bit {x : ℝ} (h : x = 1 ∨ x = -1) : sign (bit x) = x := by
  rcases h with rfl|rfl <;> norm_num [bit,sign]

theorem RankLE.card_periods (h : RankLE f r) (hs : ∀ z, f z = 1 ∨ f z = -1) :
    ∃ _ : Fintype (G ⧸ periods f), Fintype.card (G ⧸ periods f) ≤ 2^r := by
  obtain ⟨ι,t,s,hi,he⟩ := h.separating
  obtain ⟨sec,hsec⟩ := (QuotientAddGroup.mk'_surjective (periods f)).hasRightInverse
  let code (q : G ⧸ periods f) (i : ι) := bit (f (sec q + s i))
  have hc : Function.Injective code := by
    intro a b hab
    have hv (i : ι) : f (sec a+s i) = f (sec b+s i) := by
      simpa only [code,sign_bit (hs _)] using congrArg sign (congrFun hab i)
    exact (hsec a).symm.trans (((same_period _ _).mpr (he _ _ hv)).trans (hsec b))
  let : Finite (G ⧸ periods f) := Finite.of_injective code hc
  let : Fintype (G ⧸ periods f) := Fintype.ofFinite _
  refine ⟨_, (Fintype.card_le_of_injective code hc).trans ?_⟩
  rw [Fintype.card_fun,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) hi

lemma RankLE.rank_descend {H : Type} [AddCommGroup H] [Fintype H]
    (h : RankLE f r) (φ : G →+ H) (hφ : Function.Surjective φ) (g : H → Bool)
    (hg : ∀ z, sign (g (φ z)) = f z) : (additionMatrix g).rank ≤ r := by
  let := h.1
  obtain ⟨sec,hsec⟩ := hφ.hasRightInverse
  let T := LinearMap.funLeft ℝ ℝ sec
  have hl : span ℝ (Set.range (additionMatrix g).row) ≤ map T (hull f) := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨_,translate_mem f (sec x),?_⟩
    funext y
    change f (sec x + sec y) = sign (g (x+y))
    rw [← hg,map_add,hsec x,hsec y]
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hl).trans ((Submodule.finrank_map_le T (hull f)).trans h.2)

/-- Every finite-rank sign on an abelian group descends to a finite
abelian quotient of size at most two to the rank. -/
theorem RankLE.finite_quotient (h : RankLE f r) (hs : ∀ z, f z = 1 ∨ f z = -1) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (φ : G →+ H) (g : H → Bool),
      Fintype.card H ≤ 2^r ∧ (additionMatrix g).rank ≤ r ∧ ∀ z, sign (g (φ z)) = f z := by
  obtain ⟨t,hcard⟩ := h.card_periods hs
  let φ := QuotientAddGroup.mk' (periods f)
  have hφ := QuotientAddGroup.mk'_surjective (periods f)
  obtain ⟨sec,hsec⟩ := hφ.hasRightInverse
  let g (x : G ⧸ periods f) := bit (f (sec x))
  have hg (z : G) : sign (g (φ z)) = f z := by
    rw [show g (φ z) = bit (f (sec (φ z))) by rfl,sign_bit (hs _)]
    simpa only [add_zero] using (same_period (f := f) (sec (φ z)) z).mp (hsec _) 0
  exact ⟨_,_,_,φ,g,hcard,h.rank_descend φ hφ g hg,hg⟩

end LogRank.Flat
