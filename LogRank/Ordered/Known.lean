module
public import LogRank.Ordered.Locate

/-! Once one marker is fixed, localize on the half nearest the desired endpoint. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

lemma Column.reverse (h : Column (delta s i j) S T) : Column (delta s j i) S T := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun y => -f y,fun x hx y hy => ?_⟩
  simp only [← hf x hx y hy]
  exact (neg_sub _ _).symm

lemma Column.chain (h : Column (delta s i j) S T) (h' : Column (delta s j u) S T) :
    Column (delta s i u) S T := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  refine ⟨fun y => g y + f y,fun x hx y hy => ?_⟩
  simp only [← hf x hx y hy,← hg x hx y hy]
  exact (sub_add_sub_cancel _ _ _).symm

lemma Column.orient (h : Column (delta s (min i j) (max i j)) S T) :
    Column (delta s i j) S T := by
  rcases le_total i j with h'|h'
  · rwa [min_eq_left h',max_eq_right h'] at h
  rw [min_eq_right h',max_eq_left h'] at h
  exact h.reverse

lemma near (hs : VectorSteps s m c) (hi : i ≤ m) (hj : j ≤ m)
    (h₁ : i ≤ j+1) (h₂ : j ≤ i+1) (S : Finset X) (T : Finset Y) :
    BobOn (delta s i j) S T c := by
  rcases lt_trichotomy i j with h|h|h
  · rw [show j = i+1 by omega]
    exact (hs i (by omega)).on S T
  · subst j
    exact ⟨_,.leaf (fun _ => 0) c,fun _ _ _ _ => (sub_self _).symm⟩
  rw [show i = j+1 by omega]
  exact BobOn.reverse ((hs j (by omega)).on S T)

theorem known (hw : Rules w s m d) (hs : VectorSteps s m c)
    (hk : 2 ≤ k) (hkd : k ≤ d) (ha : c ≤ a) (hloc : Locate w s m k a)
    (hl : l ≤ r) (hr : r ≤ m) (hq : Quiet w s (k+1) l r S T)
    (hm : Marker w s k l r i S T) (hj : j ∈ Icc l r)
    (h₁ : i ≤ j+2^n) (h₂ : j ≤ i+2^n) :
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V ((n+1)*a) ∧ Column (delta s i j) U V := by
  induction n generalizing i j S T with
  | zero =>
    rw [pow_zero] at h₁ h₂
    have hi := (mem_Icc.mp hm.1).2.trans hr
    obtain ⟨U,hu,V,hv,hh,hc⟩ := (near hs hi ((mem_Icc.mp hj).2.trans hr) h₁ h₂ S T).column
    exact ⟨U,hu,V,hv,hh.mono (by simpa using ha),hc⟩
  | succ n ih =>
    rw [pow_succ] at h₁ h₂
    let u := (i+j)/2
    have hi' := mem_Icc.mp hm.1
    have hj' := mem_Icc.mp hj
    have hu : u ∈ Icc l r := mem_Icc.mpr (by unfold u; omega)
    have hmin : l ≤ min u j := le_min (mem_Icc.mp hu).1 hj'.1
    have hmax : max u j ≤ r := max_le (mem_Icc.mp hu).2 hj'.2
    obtain ⟨A,hA,B,hB,hg,hf⟩ :=
      hloc (min u j) (max u j) (by omega) (hmax.trans hr) S T
    have hq' := hq.restrict hA hB
    have hm' := hm.restrict hA hB
    have he : (n.succ+1)*a = a + (n+1)*a := by rw [Nat.succ_eq_add_one,Nat.succ_mul,add_comm]
    rw [he]
    rcases hf with ⟨v,hv⟩|hc
    · have hm₂ := hv.extend hmin hmax
      have hc := hw.align k hk hkd l r hl hr A B hq' i v hm' hm₂
      have hv' := mem_Icc.mp hv.1
      obtain ⟨U,hU,V,hV,hg',h'⟩ := ih hq' hm₂ hj (by unfold u at *; omega)
        (by unfold u at *; omega)
      exact ⟨U,hU.trans hA,V,hV.trans hB,hg.trans hg',(hc.restrict hU hV).chain h'⟩
    · obtain ⟨U,hU,V,hV,hg',h'⟩ := ih hq' hm' hu (by unfold u; omega) (by unfold u; omega)
      exact ⟨U,hU.trans hA,V,hV.trans hB,hg.trans hg',h'.chain (hc.orient.restrict hU hV)⟩

end LogRank.Ordered
