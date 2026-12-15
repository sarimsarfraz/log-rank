module
public import LogRank.BobRank.Labels
public import LogRank.PowersPeel.Cost

/-!
# Simultaneous labels for a path of deletions

Each player names the first test accepting their input. The players
can then run the protocol for the resulting cell. The terminal symbol
handles a path on which no deletion accepted the local input.
-/

@[expose] public section
noncomputable section
namespace LogRank.Ordered.Rank
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {f : X → Y → ℝ}
  {S U : Finset X} {T W : Finset Y} {a d r n : ℕ}


variable {B : ℕ}

def Grid (f : X → Y → ℝ) (S : Finset X) (T : Finset Y) (B n : ℕ) : Prop :=
  ∃ (a : X → ℕ) (b : Y → ℕ), (∀ x, a x ≤ n) ∧ (∀ y, b y ≤ n) ∧
    ∀ i j, BobOn f (S.filter fun x => a x = i) (T.filter fun y => b y = j) B

lemma Grid.stop (h : BobOn f S T B) (n : ℕ) : Grid f S T B n :=
  ⟨fun _ => 0,fun _ => 0,fun _ => Nat.zero_le n,fun _ => Nat.zero_le n,
    fun _ _ => h.restrict (filter_subset _ _) (filter_subset _ _)⟩

lemma Grid.rows (h : Grid f (S \ U) T B n) (hu : BobOn f U T B) : Grid f S T B (n+1) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  let c (x : X) := if x ∈ U then 0 else a x + 1
  have hc (x : X) : c x ≤ n+1 := by
    unfold c
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ha _)
  refine ⟨c,b,hc,fun y => (hb y).trans (Nat.le_succ _),fun i j => ?_⟩
  by_cases hi : i = 0
  · refine hu.restrict ?_ (filter_subset _ _)
    intro x hx
    obtain ⟨_,hx⟩ := mem_filter.mp hx
    by_contra hn
    simp [c,hn,hi] at hx
  refine (hg (i-1) j).restrict ?_ Subset.rfl
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  have hn : x ∉ U := fun h => hi (hc.symm.trans (by simp [c,h]))
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hn⟩,?_⟩
  rw [← hc]
  simp [c,hn]

lemma Grid.cols (h : Grid f S (T \ W) B n) (hw : BobOn f S W B) : Grid f S T B (n+1) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  let c (y : Y) := if y ∈ W then 0 else b y + 1
  have hc (y : Y) : c y ≤ n+1 := by
    unfold c
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (hb _)
  refine ⟨a,c,fun x => (ha x).trans (Nat.le_succ _),hc,fun i j => ?_⟩
  by_cases hj : j = 0
  · refine hw.restrict (filter_subset _ _) ?_
    intro y hy
    obtain ⟨_,hy⟩ := mem_filter.mp hy
    by_contra hn
    simp [c,hn,hj] at hy
  refine (hg i (j-1)).restrict Subset.rfl ?_
  intro y hy
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  have hn : y ∉ W := fun h => hj (hc.symm.trans (by simp [c,h]))
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hn⟩,?_⟩
  rw [← hc]
  simp [c,hn]

lemma Grid.exchange (h : Grid f S T B n) : BobOn f S T (B + 2 * Nat.clog 2 (n+1)) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  let i (x : X) : Fin (n+1) := ⟨a x,Nat.lt_succ_of_le (ha x)⟩
  let j (y : Y) : Fin (n+1) := ⟨b y,Nat.lt_succ_of_le (hb y)⟩
  have hc : Fintype.card (Fin (n+1)) ≤ 2 ^ Nat.clog 2 (n+1) := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  rw [two_mul,← Nat.add_assoc]
  refine alice i hc (fun k => bob j hc (fun l => ?_))
  refine (hg k.val l.val).restrict ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,congrArg Fin.val he⟩
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,congrArg Fin.val he⟩

open Real

def Ready (f : X → Y → ℝ) (S : Finset X) (T : Finset Y) (a B : ℕ) : Prop :=
  BobOn f S T B ∨
  (∃ U ⊆ S, exp (-(a:ℝ)) * S.card ≤ (U.card:ℝ) ∧ BobOn f U T B) ∨
  (∃ W ⊆ T, exp (-(a:ℝ)) * T.card ≤ (W.card:ℝ) ∧ BobOn f S W B)

lemma empty_of_small (h : PowersPeel.Small S T (a:ℝ) 0) : BobOn f S T B := by
  unfold PowersPeel.Small at h
  simp only [Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one] at h
  refine ⟨_,BobProtocol.leaf (fun _ => 0) B,fun x hx y hy => ?_⟩
  have h₁ : 1 ≤ (S.card:ℝ) := Nat.one_le_cast.mpr (card_pos.mpr ⟨x,hx⟩)
  have h₂ : 1 ≤ (T.card:ℝ) := Nat.one_le_cast.mpr (card_pos.mpr ⟨y,hy⟩)
  exact (h.not_ge (one_le_mul_of_one_le_of_one_le h₁ h₂)).elim

lemma deletion (hr : ∀ U ⊆ S, ∀ W ⊆ T, Ready f U W a B)
    (hs : PowersPeel.Small S T (a:ℝ) n) : Grid f S T B n := by
  induction n generalizing S T with
  | zero => exact Grid.stop (empty_of_small hs) _
  | succ n ih =>
    rcases hr S Subset.rfl T Subset.rfl with h|⟨U,hu,he,h⟩|⟨W,hw,he,h⟩
    · exact Grid.stop h _
    · refine Grid.rows (ih ?_ (hs.subtract hu he)) h
      exact fun _ ha => hr _ (ha.trans sdiff_subset)
    refine Grid.cols (ih ?_ (hs.flip.subtract hw he).flip) h
    exact fun _ ha _ hb => hr _ ha _ (hb.trans sdiff_subset)

end LogRank.Ordered.Rank
