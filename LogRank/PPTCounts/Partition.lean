module
public import LogRank.PPTCounts.Fiber

/-! Coordinate restrictions and complementary embeddings of finite site families. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Counts
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample

variable {X A : Type} {B S R U V : X → Type}

abbrev width {X : Type} (R : X → Type) [∀ j, Fintype (R j)] : X → ℕ :=
  fun j => Fintype.card (R j)

def outside (e : Picks R S) : Picks (Sites.Rest e) S :=
  fun _ => ⟨Subtype.val,Subtype.val_injective⟩

def thenPick (f : Picks U R) (e : Picks R S) : Picks U S :=
  fun j => (f j).trans (e j)

def part (e : Picks R S) (x : Coords B S) : Coords B R :=
  fun j => x j ∘ (e j)

lemma part_eq (e : Picks R S) (x y : Coords B S) :
    part e x = part e y ↔ ∀ j s, s ∈ Set.range (e j) → x j s = y j s := by
  constructor
  · rintro h j _ ⟨r,rfl⟩
    exact congrFun (congrFun h j) r
  · intro h
    exact funext fun j => funext fun r => h j (e j r) ⟨r,rfl⟩

lemma part_out (e : Picks R S) (x y : Coords B S) :
    part (outside e) x = part (outside e) y ↔
      ∀ j s, s ∉ Set.range (e j) → x j s = y j s := by
  exact ⟨fun h j s hs => congrFun (congrFun h j) ⟨s,hs⟩,
    fun h => funext fun j => funext fun s => h j _ s.property⟩

lemma outside_outside (e : Picks R S) (x y : Coords B S) :
    part (outside (outside e)) x = part (outside (outside e)) y ↔ part e x = part e y := by
  rw [part_out,part_eq]
  have h (j : X) (s : S j) : s ∉ Set.range (outside e j) ↔ s ∈ Set.range (e j) :=
    ⟨fun h => by_contra fun hn => h ⟨⟨s,hn⟩,rfl⟩,
      fun h ⟨t,ht⟩ => t.property (Set.mem_of_eq_of_mem ht h)⟩
  simp only [h]

lemma omitted (e : Picks R S) (f : Picks U R) (x y : Coords B S) :
    (part (outside f) (part e x) = part (outside f) (part e y) ∧
      part (outside e) x = part (outside e) y) ↔
      part (outside (thenPick f e)) x = part (outside (thenPick f e)) y := by
  simp only [part_out]
  constructor
  · rintro ⟨hf,he⟩ j
    exact (Site.away_trans (e j) (f j) (x j) (y j)).mp ⟨hf j,he j⟩
  · intro h
    have h' (j : X) := (Site.away_trans (e j) (f j) (x j) (y j)).mpr (h j)
    exact ⟨fun j => (h' j).1,fun j => (h' j).2⟩

variable [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)]

lemma rest_card (e : Picks R S) : width (Sites.Rest e) = width S - width R := by
  funext j
  change Fintype.card (Site.Rest (e j)) = Fintype.card (S j) - Fintype.card (R j)
  unfold Site.Rest
  rw [Fintype.card_subtype_compl (fun s => s ∈ Set.range (e j)),
    Set.card_range_of_injective (e j).injective]

omit [∀ j, DecidableEq (S j)] in
lemma width_mono (e : Picks R S) : width R ≤ width S := fun j =>
  Fintype.card_le_of_embedding (e j)

end LogRank.PPT.Counts
