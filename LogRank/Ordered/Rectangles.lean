module
public import LogRank.Ordered.Known
public import LogRank.BobRank.Main

/-! Both endpoints from a shared witness, followed by the rank reduction. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

theorem rectangles (hw : Rules w s m d) (hs : VectorSteps s m c) (hd : size m c ≤ d)
    (hk : 2 ≤ k) (hkd : k ≤ d) (ha : c ≤ a) (hloc : Locate w s m k a)
    (hl : l ≤ r) (hr : r ≤ m) (hq : Quiet w s (k+1) l r S T) :
    Hereditary (delta s l r) S T ((2*d+3)*a) := by
  intro U hu V hv _ _
  have ht := time_bound hd
  have hq' := hq.restrict hu hv
  obtain ⟨A,hA,B,hB,hg,⟨i,hm⟩|hc⟩ := hloc l r hl hr U V
  · have hi := mem_Icc.mp hm.1
    have hq₁ := hq'.restrict hA hB
    obtain ⟨A₁,hA₁,B₁,hB₁,hg₁,hc₁⟩ := known (n := d) hw hs hk hkd ha hloc hl hr hq₁ hm
      (show l ∈ Icc l r from mem_Icc.mpr ⟨le_rfl,hl⟩) (by omega) (by omega)
    obtain ⟨A₂,hA₂,B₂,hB₂,hg₂,hc₂⟩ := known (n := d) hw hs hk hkd ha hloc hl hr
      (hq₁.restrict hA₁ hB₁) (hm.restrict hA₁ hB₁)
      (show r ∈ Icc l r from mem_Icc.mpr ⟨hl,le_rfl⟩) (by omega) (by omega)
    refine ⟨A₂,(hA₂.trans hA₁).trans hA,B₂,(hB₂.trans hB₁).trans hB,?_,
      (hc₁.reverse.restrict hA₂ hB₂).chain hc₂⟩
    rw [show (2*d+3)*a = a+(d+1)*a+(d+1)*a by ring]
    exact (hg.trans hg₁).trans hg₂
  exact ⟨A,hA,B,hB,hg.mono (Nat.le_mul_of_pos_left _ (by omega)),hc⟩

omit [AddCommGroup E] in
lemma Hereditary.map {f : X → Y → E} (h : Hereditary f S T a) (g : E → Z) :
    Hereditary (fun x y => g (f x y)) S T a := by
  intro U hu V hv hU hV
  obtain ⟨A,hA,B,hB,hg,⟨v,he⟩⟩ := h U hu V hv hU hV
  exact ⟨A,hA,B,hB,hg,⟨g ∘ v,fun x hx y hy => congrArg g (he x hx y hy)⟩⟩

variable [Fintype X] [Fintype Y] [Module ℝ E]

theorem rank_protocol (hs : VectorSteps s m c) (hd : size m c ≤ d) (hl : l ≤ r) (hr : r ≤ m)
    (hh : Hereditary (delta s l r) S T a) : BobOn (delta s l r) S T (102*d*(a+d)) := by
  obtain ⟨L,g,hg⟩ := decode (delta s l r)
  have hp := hs.scalar hd (hl.trans hr) hr L
  have h := Rank.explicit (hh.map L) ((size_pos m c).trans hd)
    (hp.restrict (fun x : S => x.val) (fun y : T => y.val)).rank_le
  exact (h.map (fun z _ => g z)).congr fun x _ y _ => hg x y

theorem step (hw : Rules w s m d) (hs : VectorSteps s m c) (hd : size m c ≤ d)
    (hk : 2 ≤ k) (hkd : k ≤ d) (ha : c ≤ a) (hloc : Locate w s m k a) :
    Lower w s m (k+1) (102*d*((2*d+3)*a+d)) :=
  fun _ _ hl hr _ _ hq =>
    rank_protocol hs hd hl hr (rectangles hw hs hd hk hkd ha hloc hl hr hq)

end LogRank.Ordered
