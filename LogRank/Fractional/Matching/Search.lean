module
public import LogRank.Fractional.Matching.Public

/-!
# Detecting low-rank errors on a union of matching relations

The alphabets may differ from one relation to the next and need not
be finite. Only the relation number and a column-basis index are sent.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Matching
open Finset
open scoped Classical Matrix

variable {X Y I : Type} {Z : I → Type} {K : Type*} [Field K]
variable {A : Finset X} {B : Finset Y} {T : Finset I} {M : Matrix X Y K}

def Supported (M : Matrix X Y K) (A : Finset X) (B : Finset Y) (T : Finset I)
    (u : ∀ i, X → Z i) (v : ∀ i, Y → Z i) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, M x y ≠ 0 → ∃ i ∈ T, u i x = v i y

variable {u : ∀ i, X → Z i} {v : ∀ i, Y → Z i}

lemma Supported.route (h : Supported M A B T u v) {J : Finset Y}
    (hj : J ⊆ B) (hs : Spans Mᵀ B A J) :
    ∃ q : X → Option (T × J), ∀ x ∈ A,
      (q x = none → ∀ y ∈ B, M x y = 0) ∧
      ∀ p : T × J, q x = some p → u p.1.val x = v p.1.val p.2.val := by
  have hex (x : X) : ∃ t : Option (T × J), x ∈ A →
      (t = none → ∀ y ∈ B, M x y = 0) ∧
      ∀ p : T × J, t = some p → u p.1.val x = v p.1.val p.2.val := by
    by_cases hn : x ∈ A ∧ ∃ y ∈ B, M x y ≠ 0
    · obtain ⟨hx,y,hy,hne⟩ := hn
      obtain ⟨j,hj',hm⟩ := nonzero_basis_column hs hx hy hne
      obtain ⟨i,hi,he⟩ := h x hx j (hj hj') hm
      refine ⟨some (⟨i,hi⟩,⟨j,hj'⟩),fun _ => ⟨by simp,?_⟩⟩
      intro p hp
      rw [← Option.some.inj hp]
      exact he
    refine ⟨none,fun hx => ⟨fun _ y hy => ?_,by simp⟩⟩
    exact by_contra fun he => hn ⟨hx,y,hy,he⟩
  exact Classical.axiomOfChoice hex

def stepCost (s r : ℕ) := Nat.clog 2 (s*r + 1) + 1

variable {s r n : ℕ} {f g : X → Y → Bool}

theorem search [∀ i, DecidableEq (Z i)] (h : Supported M A B T u v) (hr : rankOn M A B ≤ r)
    (ht : T.card ≤ s) (hg : Protocol g n)
    (he : ∀ x ∈ A, ∀ y ∈ B, M x y = 0 → g x y = f x y)
    (hf : ∀ i ∈ T, ∀ c : Z i,
      On f (A.filter fun x => u i x = c) (B.filter fun y => v i y = c) n) :
    On f A B (n + T.card * stepCost s r) := by
  induction T using Finset.strongInductionOn generalizing A B with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨J,hj,hc,hs⟩ := basis_exists Mᵀ B A
      rw [rankOn_transpose] at hc
      obtain ⟨q,hq⟩ := h.route hj hs
      let k := n + (T.card-1) * stepCost s r
      have hlen : Fintype.card (Option (T × J)) ≤ s*r+1 := by
        rw [Fintype.card_option,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
        exact Nat.add_le_add_right (Nat.mul_le_mul ht (hc.le.trans hr)) 1
      have hbits : k + 1 + Nat.clog 2 (Fintype.card (Option (T × J))) ≤
          n + T.card * stepCost s r := by
        have ht' := Nat.clog_mono_right 2 hlen
        have hm : T.card * stepCost s r = (T.card - 1) * stepCost s r + stepCost s r := by
          rw [← Nat.succ_mul,show (T.card-1).succ = T.card by have := card_pos.mpr hn; omega]
        rw [hm]
        unfold k stepCost
        omega
      refine On.mono (On.alice q (n := k+1) ?_) hbits
      rintro (_|⟨i,j⟩)
      · refine ⟨g,hg.mono (by unfold k; omega),fun x hx y hy => ?_⟩
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        exact he x hx y hy ((hq x hx).1 hx' y hy)
      let A' := A.filter fun x => q x = some (i,j)
      let P (y : Y) := v i.val y = v i.val j.val
      have ha : A' ⊆ A := filter_subset _ _
      have hx' (x : X) (hx : x ∈ A') : u i.val x = v i.val j.val :=
        (hq x (ha hx)).2 _ (mem_filter.mp hx).2
      refine On.test P ?_ ?_
      · exact ((hf i.val i.property _).restrict
          (fun x hx => mem_filter.mpr ⟨ha hx,hx' x hx⟩) Subset.rfl).mono (by unfold k; omega)
      let B' := B.filter fun y => ¬P y
      have hb : B' ⊆ B := filter_subset _ _
      have hs' : Supported M A' B' (T.erase i.val) u v := by
        intro x hx y hy hm
        obtain ⟨a,hat,heq⟩ := h x (ha hx) y (hb hy) hm
        refine ⟨a,mem_erase.mpr ⟨?_,hat⟩,heq⟩
        rintro rfl
        exact (mem_filter.mp hy).2 (heq.symm.trans (hx' _ hx))
      have hi := ih _ (erase_ssubset i.property) hs' ((rankOn_mono M ha hb).trans hr)
        (card_erase_le.trans ht) (fun x hx y hy => he x (ha hx) y (hb hy))
        (fun a ha' c => (hf a (mem_erase.mp ha').2 c).restrict
          (filter_subset_filter _ ha) (filter_subset_filter _ hb))
      rw [card_erase_of_mem i.property] at hi
      exact hi
    have hzero (x : X) (hx : x ∈ A) (y : Y) (hy : y ∈ B) : M x y = 0 := by
      by_contra hm
      obtain ⟨i,hi,_⟩ := h x hx y hy hm
      exact hn ⟨i,hi⟩
    exact ⟨g,hg.mono (Nat.le_add_right _ _),fun x hx y hy => he x hx y hy (hzero x hx y hy)⟩

end LogRank.Fractional.Matching
