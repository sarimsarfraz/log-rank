module
public import LogRank.SpanWalk.Pair

/-! Two anchored tuples give the hereditary rectangles used for communication. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] {s : ℕ → X → Y → E}

variable {i j u v : ℕ} {w : Test E}


theorem local_columns (h : Anchors w s m k n) (halign : Alignment w s m b)
    (hk : 2 ≤ k) (hkb : k ≤ b) (hl : l ≤ r) (hr : r ≤ m)
    (hq : Quiet w s (k+1) l r S T) : Hereditary (delta s l r) S T (n+n) := by
  intro U hu V hv hU hV
  have hp := Nat.mul_pos (card_pos.mpr hU) (card_pos.mpr hV)
  obtain ⟨A,hA,B,hB,hg,hf⟩ := h l r l (mem_Icc.mpr ⟨le_rfl,hl⟩) hr U V hp
  rcases hf with hc|ha
  · exact ⟨A,hA,B,hB,hg.mono (Nat.le_add_right _ _),hc⟩
  obtain ⟨A',hA',B',hB',hg',hf'⟩ :=
    h l r r (mem_Icc.mpr ⟨hl,le_rfl⟩) hr A B (large_pos hg hp)
  refine ⟨A',hA'.trans hA,B',hB'.trans hB,hg.trans hg',?_⟩
  rcases hf' with hc|hb
  · exact hc
  exact halign k hk hkb l r hl hr A' B'
    (hq.restrict (hA'.trans (hA.trans hu)) (hB'.trans (hB.trans hv)))
    l r (ha.restrict hA' hB') hb

variable [Module ℝ E] [Fintype X] [Fintype Y]

theorem convert_anchors (h : Anchors w s m k n) (halign : Alignment w s m b)
    (hk : 2 ≤ k) (hkb : k ≤ b) (hn : Narrow s m q) (hs : VectorSteps s m c)
    (hd : size q c ≤ d) : Lower w s m (k+1) (102*d*(n+n+d)) := by
  intro l r hl hr S T hq
  have hh := local_columns h halign hk hkb hl hr hq
  obtain ⟨L,g,hg⟩ := decode (delta s l r)
  have hp := hn.scalar hs hd L (hl.trans hr) hr
  have ht := Rank.explicit (hh.map L) ((size_pos q c).trans hd)
    (hp.restrict (fun x : S => x.val) (fun y : T => y.val)).rank_le
  exact (ht.map (fun z _ => g z)).congr fun x _ y _ => hg x y

end LogRank.SpanWalk
