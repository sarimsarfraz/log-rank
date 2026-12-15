module
public import LogRank.AltChart.Switch
public import LogRank.PermutationNetwork.Spec

/-! One stage of independent, disjoint, even permutations. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open PermutationNetwork

def batch (i : I) (L : List (Finset α)) : Set (Alt I α) :=
  (L.map fun b => (((AA b).map (coord i)) : Set (Alt I α))).prod

lemma batch_cons (i : I) (b : Finset α) (L : List (Finset α)) :
    batch i (b::L) = (((AA b).map (coord i)) : Set (Alt I α)) * batch i L := by
  simp only [batch,List.map_cons,List.prod_cons]

lemma batch_nil (i : I) : batch (α := α) i [] = {1} := rfl

lemma batch_range {i : I} {L : List (Finset α)} {g : Alt I α} (hg : g ∈ batch i L) :
    g ∈ (coord i).range := by
  induction L generalizing g with
  | nil =>
    rw [batch_nil, Set.mem_singleton_iff] at hg
    exact hg.symm ▸ (coord i).range.one_mem
  | cons b L ih =>
    rw [batch_cons] at hg
    obtain ⟨_,⟨x,_,rfl⟩,y,hy,rfl⟩ := hg
    exact (coord i).range.mul_mem ⟨x,rfl⟩ (ih hy)

lemma batch_realizes {L : List (Finset α)} {w : Perm α}
    (i : I) (h : layer L w) :
    ∃ g : alternatingGroup α, (g:Perm α) = w ∧ coord i g ∈ batch i L := by
  obtain ⟨p,hp,rfl⟩ := h
  induction hp with
  | nil => exact ⟨1,rfl,by simp [batch_nil]⟩
  | @cons b v L p hv _ ih =>
    obtain ⟨g,hg,hm⟩ := ih
    let u : alternatingGroup α := ⟨v,Perm.mem_alternatingGroup.mpr hv.1⟩
    have hu : u ∈ AA b := mem_AA.mpr hv.2
    refine ⟨u*g,?_,?_⟩
    · change v * (g:Perm α) = _
      rw [hg,List.prod_cons]
    rw [map_mul,batch_cons]
    exact ⟨_,⟨u,hu,rfl⟩,_,hm,rfl⟩

lemma batch_avoids {i : I} {L : List (Finset α)} {g : Alt I α} (hg : g ∈ batch i L)
    {x : α} (hx : ∀ b ∈ L, x ∉ b) : (g i:Perm α) x = x := by
  induction L generalizing g with
  | nil =>
    rw [batch_nil,Set.mem_singleton_iff] at hg
    rw [hg]
    rfl
  | cons b L ih =>
    rw [batch_cons] at hg
    obtain ⟨_,⟨v,hv,rfl⟩,y,hy,rfl⟩ := hg
    have he := ih hy (fun c h => hx c (List.mem_cons_of_mem b h))
    have hv' := Perm.notMem_support.mp (fun h => hx b List.mem_cons_self (mem_AA.mp hv h))
    change ((coord i v) i:Perm α) ((y i:Perm α) x) = x
    rw [he]
    simpa only [coord,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same] using hv'

end LogRank.AltChart
