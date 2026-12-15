module
public import LogRank.SpanWalk.Anchor
public import LogRank.SpanWalk.Fast

/-! An ordered list of active steps gives the two-height bound. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] {s : ℕ → X → Y → E}

variable {i j u v : ℕ} {w : Test E}


def stepRadius (a : ℕ) (i : ↥(Ico l r)) : ℕ := i.val-a + (a-(i.val+1))

lemma quiet_steps (hl : l ≤ r) (h : ∀ x ∈ S, ∀ y ∈ T, ∀ i : ↥(Ico l r), ¬ active s i x y) :
    Column (delta s l r) S T := by
  refine ⟨fun _ => 0,fun x hx y hy => ?_⟩
  by_contra hn
  obtain ⟨i,hi,he⟩ := nonzero_step hl hn
  exact h x hx y hy ⟨i,hi⟩ he

lemma from_step (ha : a ∈ Icc l r) (i : ↥(Ico l r)) (hc : Column (delta s i (i.val+1)) S T)
    (hb : ∀ j : ↥(Ico l r), stepRadius a j < stepRadius a i →
      ∀ x ∈ S, ∀ y ∈ T, ¬ active s j x y) :
    Column (delta s a i) S T := by
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp i.property
  rcases le_or_gt a i.val with h|h
  · apply quiet_steps h
    intro x hx y hy j
    have := mem_Ico.mp j.property
    let z : ↥(Ico l r) := ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    exact hb z (by unfold stepRadius z; dsimp; omega) x hx y hy
  have hh : Column (delta s (i.val+1) a) S T := by
    apply quiet_steps h
    intro x hx y hy j
    have := mem_Ico.mp j.property
    let z : ↥(Ico l r) := ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    exact hb z (by unfold stepRadius z; dsimp; omega) x hx y hy
  exact (hc.chain hh).reverse

lemma centered_pair (hpair : ∀ z, w 2 z ↔ z 0 ≠ z 1) (ha : a ∈ Icc l r) (i : ↥(Ico l r))
    (hc : Column (delta s i (i.val+1)) S T) (hf : Column (delta s a i) S T)
    (he : ∀ x ∈ S, ∀ y ∈ T, active s i x y) : Marker w s 2 l r a S T := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp i.property
  let u : ↥(Icc l r) := ⟨i,mem_Icc.mpr ⟨hl,hr.le⟩⟩
  let v : ↥(Icc l r) := ⟨i.val+1,mem_Icc.mpr ⟨by omega,hr⟩⟩
  let τ : Times l r 2 := ![u,v]
  refine ⟨ha,τ,?_,?_⟩
  · obtain ⟨g,hg⟩ := hf.chain hc
    obtain ⟨f,hf⟩ := hf
    refine ⟨fun y => ![f y,g y],fun x hx y hy => ?_⟩
    funext j
    fin_cases j
    · exact hf x hx y hy
    exact hg x hx y hy
  intro x hx y hy
  apply (hpair _).mpr
  change s i x y - s a x y ≠ s (i.val+1) x y - s a x y
  intro hz
  exact he x hx y hy (sub_eq_zero.mpr (sub_left_injective hz).symm)

def pairCost (d c : ℕ) := (d+1)*uniformCost d c + c

lemma steps_cheap (hs : VectorSteps s m c) (hr : r ≤ m) :
    Cheap (active (l := l) (r := r) s) c := by
  intro i S T
  obtain ⟨U,hu,V,hv,hg,_,he⟩ :=
    ((hs i ((mem_Ico.mp i.property).2.trans_le hr)).on S T).extract (fun z _ => z ≠ 0)
  exact ⟨U,hu,V,hv,hg,he⟩

theorem two [Module ℝ E] [Fintype X] [Fintype Y] (hpair : ∀ z, w 2 z ↔ z 0 ≠ z 1)
    (hn : Narrow s m q) (hs : VectorSteps s m c) (hd : size q c ≤ d) :
    Anchors w s m 2 (pairCost d c) := by
  intro l r a ha hr S T _
  obtain ⟨U,hu,V,hv,hg,hf⟩ := fast (step_ranks (l := l) hn hs hd hr)
    (steps_cheap hs hr) (stepRadius a) S T
  rcases hf with h|⟨i,he,hb⟩
  · exact ⟨U,hu,V,hv,hg.mono (Nat.le_add_right _ c),
      Or.inl (quiet_steps ((mem_Icc.mp ha).1.trans (mem_Icc.mp ha).2) h)⟩
  have hD : BobOn (delta s i (i.val+1)) U V c :=
    (hs i ((mem_Ico.mp i.property).2.trans_le hr)).on U V
  obtain ⟨A,hA,B,hB,hh,hc⟩ := hD.column
  have h' := from_step ha i hc (fun j hj x hx y hy => hb j hj x (hA hx) y (hB hy))
  exact ⟨A,hA.trans hu,B,hB.trans hv,hg.trans hh,Or.inr
    (centered_pair hpair ha i hc h' (fun x hx y hy => he x (hA hx) y (hB hy)))⟩

end LogRank.SpanWalk
