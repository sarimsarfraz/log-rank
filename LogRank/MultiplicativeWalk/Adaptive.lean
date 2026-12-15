module

public import LogRank.MultiplicativeWalk.Walk

/-!
# Adaptive descent and its derivation from private paths
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

variable {χ : I → X → Bool} {S A : Finset X} {V W : Submodule ℝ (X → ℝ)}
  {h : ℕ} {g g' q : X → Bool} {v : X → ℝ}

lemma Fits.transfer (hv : Fits A V v) (ha : A ⊆ S) (h : ∀ u ∈ V, Fits S W u) :
    Fits A W v := by
  obtain ⟨u,hu,he⟩ := hv
  exact ((h u hu).restrict ha).congr he

lemma Defend.start (hp : Defend χ g h S V) : Fits S V (fun x => sign (g x)) := by
  cases h with
  | zero => exact hp
  | succ h => exact hp.1

/-- The state depends only on the space of restricted functions. -/
lemma Defend.transfer (hp : Defend χ g h S V) (ha : A ⊆ S)
    (hc : ∀ u ∈ V, Fits A W u) : Defend χ g h A W := by
  have he := (hp.start.restrict ha).transfer Subset.rfl hc
  cases h with
  | zero => exact he
  | succ h =>
    refine ⟨he,fun B hb => ?_⟩
    rcases hp.2 B (hb.trans ha) with hf|⟨i,hi,U,hU,hu⟩
    · exact Or.inl hf
    exact Or.inr ⟨i,hi,U,fun u hv => ⟨(hU u hv).1.transfer hb hc,
      (hU u hv).2.transfer hb hc⟩,hu⟩

lemma Defend.restrict (hp : Defend χ g h S V) (ha : A ⊆ S) : Defend χ g h A V :=
  hp.transfer ha (fun u hu => ⟨u,hu,fun _ _ => rfl⟩)

lemma Defend.project (hp : Defend χ g h S V) (ha : A ⊆ S) : Defend χ g h A (cut V A) :=
  hp.transfer ha (fun u hu => ⟨mask A u,Submodule.mem_map.mpr ⟨u,hu,rfl⟩,
    fun _ hx => ite_eq_left hx⟩)

lemma Defend.step (hp : Defend χ g (h+1) S V) :
    Flat S g ∨ ∃ i : I, ¬ Flat S (χ i) ∧ Defend χ g h S (splitSpace V S (χ i)) := by
  rcases hp.2 S Subset.rfl with hf|⟨i,hi,U,hU,hu⟩
  · exact Or.inl hf
  exact Or.inr ⟨i,hi,hu.transfer Subset.rfl (fun u hv => (hU u hv).1.split (hU u hv).2)⟩

lemma vanish_out (hv : v ∈ vanish V S) : v ∈ V ∧ ∀ x ∈ S, v x = 0 := by
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
  refine ⟨u.property,fun x hx => ?_⟩
  have he := congrFun (LinearMap.mem_ker.mp hu) x
  change (if x ∈ S then u.val x else 0) = 0 at he
  rw [ite_eq_left hx] at he
  exact he

lemma stable_split (hv : v ∈ splitSpace V S q) :
    v ∈ V ∧ Fits S (splitSpace V S q) (fun x => v x * sign (q x)) := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨hu',he⟩ := vanish_out hu
  obtain ⟨hw',hf⟩ := vanish_out hw
  refine ⟨V.add_mem hu' hw',u + -w,
    Submodule.mem_sup.mpr ⟨u,hu,-w,Submodule.neg_mem _ hw,rfl⟩,fun x hx => ?_⟩
  cases hc : q x with
  | false =>
    have := he x (mem_filter.mpr ⟨hx,hc⟩)
    simp [this,sign,hc]
  | true =>
    have := hf x (mem_filter.mpr ⟨hx,hc⟩)
    simp [this,sign,hc]

lemma split_transfer (hv : v ∈ splitSpace V S q) :
    Fits S V v ∧ Fits S V (fun x => v x * sign (q x)) := by
  obtain ⟨hu,hv'⟩ := stable_split hv
  exact ⟨⟨v,hu,fun _ _ => rfl⟩,hv'.transfer Subset.rfl
    (fun u hh => ⟨u,(stable_split hh).1,fun _ _ => rfl⟩)⟩

lemma Route.weaken (hp : Route χ S V (h+1) g) : Route χ S V h g := by
  obtain ⟨hf,l,m,i,s,z,b,hl,hz,he,hm,hs,hp⟩ := hp
  exact ⟨hf,l,m,i,s,z,b,hl,hz,he,hm,hs,fun j hj hu B hB hc =>
    hp j hj hu B hB (by omega)⟩

lemma flat_transfer (hf : Flat S g') {r : ℝ}
    (hr : ∀ x ∈ S, sign (g x) = r * sign (g' x)) : Flat S g := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨b,hb⟩ := hf
    refine ⟨g x,fun y hy => sign_inj ?_⟩
    rw [hr x hx,hr y hy,hb x hx,hb y hy]
  exact ⟨false,fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- If the last recorded generator remains nonconstant it is legal to
reuse it. Once it becomes constant the remaining path gives a new move. -/
theorem Route.defend_aux (hp : Route χ S V h g') (hg : Fits S V (fun x => sign (g x)))
    (hr : ∀ A ⊆ S, (∃ r : ℝ, ∀ x ∈ A, sign (g x) = r * sign (g' x)) ∨
      ∃ i, ¬ Flat A (χ i) ∧ ∀ v ∈ V, Fits A V (fun x => v x * sign (χ i x))) :
    Defend χ g h S V := by
  induction h generalizing S V g' with
  | zero => exact hg
  | succ h ih =>
    refine ⟨hg,fun A ha => ?_⟩
    rcases hr A ha with ⟨r,he⟩|⟨i,hi,hv⟩
    · rcases (hp.restrict ha).step with hf|⟨i,hi,hp'⟩
      · exact Or.inl (flat_transfer hf he)
      let U := splitSpace V A (χ i)
      refine Or.inr ⟨i,hi,U,fun _ h => split_transfer h,ih hp' ?_ ?_⟩
      · have hv : Fits A V (fun x => sign (g x) * sign (χ i x)) := by
          have hs := hp'.1.transfer (W := V) Subset.rfl
            (fun u hh => ⟨u,(stable_split hh).1,fun _ _ => rfl⟩)
          refine (hs.smul r).congr fun x hx => ?_
          rw [he x hx,sign_twist,mul_assoc]
        exact (hg.restrict ha).split hv
      intro B hb
      by_cases hf : Flat B (χ i)
      · obtain ⟨b,hb'⟩ := hf
        refine Or.inl ⟨r*sign b,fun x hx => ?_⟩
        rw [he x (hb hx),sign_twist,hb' x hx]
        calc
          r * sign (g' x) = r * sign (g' x) * (sign b * sign b) := by rw [sign_cancel,mul_one]
          _ = _ := by ring
      exact Or.inr ⟨i,hf,fun _ h => (stable_split h).2.restrict hb⟩
    exact Or.inr ⟨i,hi,V,fun u hu => ⟨⟨u,hu,fun _ _ => rfl⟩,hv u hu⟩,
      ih (hp.weaken.restrict ha) (hg.restrict ha) (fun B hb => hr B (hb.trans ha))⟩

lemma Route.defend (hp : Route χ S V h g) : Defend χ g h S V :=
  hp.defend_aux hp.1 (fun _ _ => Or.inl ⟨1,fun x _ => (one_mul (sign (g x))).symm⟩)

theorem Paths.adaptive [Fintype X] {f : X → Y → Bool} (hp : Paths χ f V h) (hh : 1 ≤ h) :
    Adaptive χ f V h := fun y => (hp.route hh y).defend

#print axioms Paths.adaptive

end LogRank.MultiplicativeWalk
