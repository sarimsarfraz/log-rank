module
public import LogRank.AltTuple.Blocks

/-! Independent choices of images for disjoint blocks of equal size. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

theorem place_blocks {k r : ℕ} (B : I → Finset X)
    (hB : Pairwise (fun i j => _root_.Disjoint (B i) (B j)))
    (hc : ∀ i, (B i).card = k) (hk : 2 ≤ k)
    (hN : k * (Fintype.card I * r) ≤ Fintype.card X) :
    ∃ g : (I → Fin r) → alternatingGroup X,
      ∀ f f' i j, (i,f i) ≠ (j,f' j) →
        _root_.Disjoint (g f • B i) (g f' • B j) := by
  obtain ⟨C,hC,hd⟩ := blocks_indexed (I × Fin r) X (k := k)
    (by rwa [Fintype.card_prod,Fintype.card_fin])
  have h (f : I → Fin r) : ∃ g : alternatingGroup X, ∀ i, g • B i = C (i,f i) := by
    apply conj_blocks (C := fun i => C (i,f i)) hB
    · intro i j hn
      exact hd (mt (congrArg Prod.fst) hn)
    · exact fun i => (hc i).trans (hC _).symm
    exact fun i => hk.trans_eq (hc i).symm
  choose g hg using h
  refine ⟨g,fun f f' i j hn => ?_⟩
  rw [hg,hg]
  exact hd hn

theorem place_union {k r : ℕ} (B : I → Finset X)
    (hB : Pairwise (fun i j => _root_.Disjoint (B i) (B j)))
    (hc : ∀ i, (B i).card = k) (hk : 2 ≤ k)
    (hN : k * (Fintype.card I * r) ≤ Fintype.card X) :
    ∃ g : (I → Fin r) → alternatingGroup X,
      Function.Injective (fun f => g f • univ.biUnion B) := by
  obtain ⟨g,hg⟩ := place_blocks B hB hc hk hN
  refine ⟨g,?_⟩
  intro f f' e
  funext i
  by_contra h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B i).card by rw [hc]; omega)
  change g f • univ.biUnion B = g f' • univ.biUnion B at e
  have hy : g f • x ∈ g f' • univ.biUnion B := by
    rw [← e]
    exact mem_smul_finset.mpr ⟨x,mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := mem_smul_finset.mp hy
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  have hn : (i,f i) ≠ (j,f' j) := by
    rintro hh
    obtain rfl := congrArg Prod.fst hh
    exact h (congrArg Prod.snd hh)
  exact Finset.disjoint_left.mp (hg f f' i j hn)
    (mem_smul_finset.mpr ⟨x,hx,rfl⟩) (mem_smul_finset.mpr ⟨y,hj,he⟩)

end LogRank.AltTuple
