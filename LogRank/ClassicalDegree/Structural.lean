module
public import LogRank.StructuralSpec
public import LogRank.ClassicalDegree.Nonsingular
public import LogRank.ClassicalDegree.Binary
public import LogRank.ClassicalDegree.Torus

/-!
# The nonsingular quadratic case of the structural alternative

There is no dimension or characteristic restriction. The small
dimensions use either a metabelianity obstruction or square dilations
of the single root. The remaining cases use two or more pairs.
-/

@[expose] public section
noncomputable section
namespace LogRank
open ClassicalDegree
open scoped Classical

variable {F S : Type} [Field F] [Finite F] [Group S]

theorem ClassicalDegree.One.separated [Nontrivial S] {t : ℕ}
    (q : QuadraticForm F (Fin t → F)) (w : Fin t → F)
    (ht : t ≤ 2) (hw : q w ≠ 0)
    (h : CentralImage (O q) S ∨ CentralImage (_root_.commutator (O q)) S) :
    ManySeparated S := by
  have hw' : w ≠ 0 := fun h => hw (by rw [h,QuadraticMap.map_zero])
  have hc := (Nat.card_le_card_of_injective _ (O q).subtype_injective).trans SimpleDegree.sl_size
  have hm : Fintype.card (Coord 1 t) ≤ 4 := by
    simp only [Coord,Index,Fintype.card_sum,Fintype.card_fin]
    omega
  exact torus_separated _ (U_add q w) (U_inj q w hw') _ (U_torus q w) _ (weyl_inverts q w hw)
    hc ((Nat.pow_le_pow_left hm 2).trans (by decide)) h

theorem StructuralFactor.of_nonsingular [IsSimpleGroup S] (hna : ¬IsMulCommutative S)
    {m : Type} [Fintype m] [DecidableEq m] {Q : QuadraticForm F (m → F)} (hq : Nonsingular Q)
    (h : CentralImage (specialO Q) S ∨ CentralImage (_root_.commutator (specialO Q)) S) :
    StructuralFactor S := by
  by_cases hm : Fintype.card m ≤ 2
  · have he := binary_or_less hq hm
    rcases h with ⟨p,hp,_⟩|⟨p,hp,_⟩
    · exact False.elim (hna (he.surjective p hp).simple)
    exact False.elim (hna ((he.subgroup _).surjective p hp).simple)
  obtain ⟨n,t,q,hd,ht,ha,⟨e⟩⟩ := hq.model
  have hn := h.imp (fun a => a.pull e) (fun a => a.pull (derivedEquiv e))
  by_cases hn' : 2 ≤ n
  · exact Or.inl (Or.inr (Or.inl ⟨F,inferInstance,inferInstance,n,t,q,hn',by omega,hn⟩))
  have hn' : n = 1 := by omega
  subst n
  let _ : Nonempty (Fin t) := ⟨⟨0,by omega⟩⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (One.separated q 1 ht (fun hq => one_ne_zero (ha _ hq)) hn)))))

end LogRank
