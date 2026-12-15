module
public import LogRank.MixedAnd.Gates.Degree

/-!
# A sensitive set at every completion

Take a nonzero coordinate difference. The difference lowers product
degree by one. Induction finds a fixed small set on which we can make
that difference nonzero from any starting point. Adding the differenced
coordinate gives a sensitive set at every point of the cube.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset PrivateDegree
open scoped Classical

variable {I : Type} [DecidableEq I] {p : Cube I → ℝ} {d : ℕ}

def delta (p : Cube I → ℝ) (i : I) (a b : Bool) (x : Cube I) :=
  p (Function.update x i a) - p (Function.update x i b)

lemma Expansion.delta (h : Expansion p (d+1)) (i : I) (a b : Bool) :
    Expansion (delta p i a b) d := by
  obtain ⟨A,_,g,hg,hs⟩ := h
  refine ⟨A,inferInstance,fun j => Gates.delta (g j) i a b,?_,?_⟩
  · intro x
    simp only [Gates.delta,hg,sum_sub_distrib]
  intro j
  obtain ⟨S,hS,hl⟩ := hs j
  by_cases hi : i ∈ S
  · refine ⟨S.erase i,by rw [card_erase_of_mem hi]; omega,?_⟩
    intro x y hxy
    have he (v : Bool) : g j (Function.update x i v) = g j (Function.update y i v) := by
      apply hl
      intro k hk
      by_cases hki : k = i
      · subst k
        simp
      simpa [hki] using hxy k (mem_erase.mpr ⟨hki,hk⟩)
    simp only [Gates.delta,he]
  have he (x : Cube I) : Gates.delta (g j) i a b x = 0 := by
    apply sub_eq_zero.mpr
    apply hl
    intro k hk
    have hki : k ≠ i := fun he => hi (he ▸ hk)
    simp [hki]
  exact ⟨∅,by simp,fun x y _ => (he x).trans (he y).symm⟩

variable [Fintype I]

private lemma coordinate (hne : ∃ x y, p x ≠ p y) :
    ∃ i a b z, delta p i a b z ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := hne
  let B := univ.filter fun t => p t ≠ p x
  obtain ⟨t,ht,hm⟩ := exists_min_image B (fun t => (change x t).card)
    ⟨y,mem_filter.mpr ⟨mem_univ _,hxy.symm⟩⟩
  have hp := (mem_filter.mp ht).2
  have hn : (change x t).Nonempty := by
    by_contra! h
    apply hp
    congr 1
    funext j
    by_contra hne
    have hj : j ∈ change x t := mem_change.mpr (Ne.symm hne)
    simp [h] at hj
  obtain ⟨i,hi⟩ := hn
  let w := Function.update t i (x i)
  have hs : change x w ⊆ change x t := by
    intro j hj
    by_cases he : j = i
    · subst j
      simp [w] at hj
    simpa [w,he] using hj
  have hw : p w = p x := by
    by_contra h
    have hw' : w ∈ B := mem_filter.mpr ⟨mem_univ _,h⟩
    have eq := eq_of_subset_of_card_le hs (hm w hw')
    have : i ∈ change x w := eq.symm ▸ hi
    simp [w] at this
  refine ⟨i,t i,x i,t,sub_ne_zero.mpr ?_⟩
  simpa [w] using show p t ≠ p w from fun he => hp (he.trans hw)

theorem Expansion.pivot (h : Expansion p d) (hne : ∃ x y, p x ≠ p y) :
    ∃ S : Finset I, S.card ≤ d ∧ ∀ x, ∃ y, change x y ⊆ S ∧ p y ≠ p x := by
  induction d generalizing p with
  | zero =>
    obtain ⟨A,_,g,hg,hs⟩ := h
    obtain ⟨x,y,hxy⟩ := hne
    exfalso
    apply hxy
    rw [hg,hg]
    apply sum_congr rfl
    intro j _
    obtain ⟨S,hS,hl⟩ := hs j
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    exact hl _ _ (by simp [he])
  | succ d ih =>
    obtain ⟨i,a,b,z,hz⟩ := coordinate hne
    let q := Gates.delta p i a b
    have hq : ∃ S : Finset I, S.card ≤ d ∧ ∀ x, ∃ y, change x y ⊆ S ∧ q y ≠ 0 := by
      by_cases hn : ∃ t, q t = 0
      · obtain ⟨t,ht⟩ := hn
        obtain ⟨S,hS,hs⟩ := ih (h.delta i a b) ⟨z,t,fun he => hz (he.trans ht)⟩
        refine ⟨S,hS,fun x => ?_⟩
        by_cases hx : q x = 0
        · obtain ⟨y,hy,hne⟩ := hs x
          exact ⟨y,hy,fun he => hne (he.trans hx.symm)⟩
        exact ⟨x,by simp [change],hx⟩
      exact ⟨∅,by simp,fun x => ⟨x,by simp [change],fun he => hn ⟨x,he⟩⟩⟩
    obtain ⟨S,hS,hs⟩ := hq
    refine ⟨insert i S,(card_insert_le ..).trans (Nat.succ_le_succ hS),fun x => ?_⟩
    obtain ⟨y,hy,hne⟩ := hs x
    have hu (u : Bool) : change x (Function.update y i u) ⊆ insert i S := by
      intro j hj
      by_cases hji : j = i
      · exact mem_insert.mpr (Or.inl hji)
      exact mem_insert.mpr (Or.inr (hy (by simpa [hji] using hj)))
    by_cases ha : p (Function.update y i a) = p x
    · exact ⟨_,hu b,fun hb => hne (sub_eq_zero.mpr (ha.trans hb.symm))⟩
    exact ⟨_,hu a,ha⟩

end LogRank.Gates
