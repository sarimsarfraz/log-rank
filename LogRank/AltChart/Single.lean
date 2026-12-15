module
public import LogRank.AltChart.Stage
public import LogRank.PermutationNetwork

/-! Encoding a whole alternating factor by a product of cyclic groups. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open PermutationNetwork

def run (i : I) (L : List (List (Finset α))) : Set (Alt I α) :=
  (L.map (batch i)).prod

lemma run_nil (i : I) : run (α := α) i [] = {1} := rfl

lemma run_cons (i : I) (b : List (Finset α)) (L : List (List (Finset α))) :
    run i (b::L) = batch i b * run i L := by
  simp only [run,List.map_cons,List.prod_cons]

lemma run_range {i : I} {L : List (List (Finset α))} {g : Alt I α} (hg : g ∈ run i L) :
    g ∈ (coord i).range := by
  induction L generalizing g with
  | nil =>
    rw [run_nil,Set.mem_singleton_iff] at hg
    exact hg.symm ▸ (coord i).range.one_mem
  | cons b L ih =>
    rw [run_cons] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    exact (coord i).range.mul_mem (batch_range hx) (ih hy)

lemma run_realizes {L : List (List (Finset α))} {w : List (Perm α)}
    (i : I) (h : List.Forall₂ layer L w) :
    ∃ g : alternatingGroup α, (g:Perm α) = w.prod ∧ coord i g ∈ run i L := by
  induction h with
  | nil => exact ⟨1,rfl,by simp [run_nil]⟩
  | @cons b v L w hv _ ih =>
    obtain ⟨g,hg,hm⟩ := ih
    obtain ⟨u,hu,ha⟩ := batch_realizes i hv
    refine ⟨u*g,?_,?_⟩
    · change (u:Perm α) * (g:Perm α) = _
      rw [hu,hg,List.prod_cons]
    rw [map_mul,run_cons]
    exact ⟨_,ha,_,hm,rfl⟩

variable [Finite T] {p : T →* Alt I α}

lemma run_cover (hp : Function.Surjective p) (i : I) (L : List (List (Finset α)))
    (hl : ∀ B ∈ L, B.Pairwise Disjoint ∧ ∀ b ∈ B, 5 ≤ b.card ∧ b.card ≤ 8) :
    Covers p (run i L) (fun S => L.length * (S i).card) := by
  induction L with
  | nil => rw [run_nil]; exact Covers.one _ _
  | cons B L ih =>
    obtain ⟨hd,hb⟩ := hl B List.mem_cons_self
    have h := (stage hp i B hd hb).inflate (e := fun S => (S i).card)
      (fun S => card_le_card inter_subset_left)
    rw [run_cons]
    refine h.mul (ih (fun b he => hl b (List.mem_cons_of_mem B he)))
      (fun S g _ => card_smul_finset (g i) (S i)) ?_
    intro S
    rw [List.length_cons,Nat.succ_mul]

theorem single (hp : Function.Surjective p) (i : I) (hm : 5 ≤ Fintype.card α) :
    Covers p ((coord (α := α) i).range : Set (Alt I α))
      (fun S => 8 * Nat.clog 2 (Fintype.card α) * (S i).card) := by
  obtain ⟨L,hL,hl,hs⟩ := network_sharp α hm
  have he : run i L = ((coord (α := α) i).range : Set (Alt I α)) := by
    apply Set.Subset.antisymm (fun _ h => run_range h)
    rintro _ ⟨g,rfl⟩
    obtain ⟨w,hw,he⟩ := hs g.val (Perm.mem_alternatingGroup.mp g.property)
    obtain ⟨u,hu,hh⟩ := run_realizes i hw
    rwa [← show u = g from Subtype.ext (hu.trans he)]
  have h := run_cover hp i L hl
  rwa [he,hL] at h

end LogRank.AltChart
