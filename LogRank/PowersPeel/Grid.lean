module
public import LogRank.PowersPeel.Spec

/-!
# Public cells from successive deletions

Index a deleted set by zero and increment the remaining labels. The
cell for a deleted row lies entirely on the opposite side that was
present at deletion time, regardless of its column label. This
formulation treats later changes of side by transposition.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersPeel
open Finset Fractional
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool}
variable {S U : Finset X} {T W : Finset Y} {B n : ℕ}

def Grid (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (B n : ℕ) : Prop :=
  ∃ (a : X → ℕ) (b : Y → ℕ), (∀ x, a x ≤ n) ∧ (∀ y, b y ≤ n) ∧
    ∀ i j, On f (S.filter fun x => a x = i) (T.filter fun y => b y = j) B

lemma Grid.stop (h : On f S T B) (n : ℕ) : Grid f S T B n :=
  ⟨fun _ => 0,fun _ => 0,fun _ => Nat.zero_le n,fun _ => Nat.zero_le n,
    fun _ _ => h.restrict (filter_subset _ _) (filter_subset _ _)⟩

lemma Grid.flip (h : Grid f S T B n) : Grid (fun y x => f x y) T S B n := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  exact ⟨b,a,hb,ha,fun j i => (hg i j).flip⟩

lemma Grid.rows (h : Grid f (S \ U) T B n) (hu : On f U T B) : Grid f S T B (n+1) := by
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

lemma Grid.cols (h : Grid f S (T \ W) B n) (hw : On f S W B) : Grid f S T B (n+1) :=
  (h.flip.rows hw.flip).flip

lemma Grid.exchange (h : Grid f S T B n) : On f S T (B + 2 * Nat.clog 2 (n+1)) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  let i (x : X) : Fin (n+1) := ⟨a x,Nat.lt_succ_of_le (ha x)⟩
  let j (y : Y) : Fin (n+1) := ⟨b y,Nat.lt_succ_of_le (hb y)⟩
  rw [two_mul,← Nat.add_assoc,← Fintype.card_fin (n+1)]
  refine On.alice i (fun k => On.bob j (fun l => ?_))
  refine (hg k.val l.val).restrict ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,congrArg Fin.val he⟩
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,congrArg Fin.val he⟩

end LogRank.PowersPeel
