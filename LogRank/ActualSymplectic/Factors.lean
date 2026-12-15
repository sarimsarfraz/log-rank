module

public import LogRank.ActualSymplectic.Simple
public import LogRank.SimpleDegree.Cover
public import LogRank.Alphabet.Closure
public import LogRank.LinearSpec

/-!
# Nonabelian composition factors of the finite symplectic groups
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

variable {m : Type} [Fintype m] [DecidableEq m] (F)

lemma reindex_J (e : m ≃ n) :
    reindexRingEquiv F (e.sumCongr e) (J m F) = J n F := by
  change Matrix.reindex (e.sumCongr e) (e.sumCongr e) (J m F) = _
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [reindex_apply,J,Matrix.one_apply]

def reindex (e : m ≃ n) : symplecticGroup m F ≃* symplecticGroup n F where
  toEquiv := (Matrix.reindex (e.sumCongr e) (e.sumCongr e)).subtypeEquiv fun A => by
    let p := reindexRingEquiv F (e.sumCongr e)
    change A ∈ symplecticGroup m F ↔ p A ∈ symplecticGroup n F
    rw [SymplecticGroup.mem_iff,SymplecticGroup.mem_iff,← p.injective.eq_iff,
      map_mul,map_mul,show p (J m F) = _ from reindex_J F e]
    rfl
  map_mul' A B := Subtype.ext (map_mul (reindexRingEquiv ..) A.val B.val)

variable [Finite F]

theorem listed_sp_fin (m : ℕ) : OnFactors (symplecticGroup (Fin m) F) ListedFactor := by
  by_cases h : 0 < m ∧ (3 ≤ m ∨ (2 ≤ m ∧ 3 ≤ Nat.card F) ∨ 4 ≤ Nat.card F)
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.1
    have : IsSimpleGroup (PSp (Fin m) F) := psp_simple (by rw [Fintype.card_fin]; exact h.2)
    refine OnFactors.normal (center (symplecticGroup (Fin m) F)) OnFactors.of_solvable ?_
    exact OnFactors.of_simple (G := PSp (Fin m) F) (fun _ _ e =>
      Or.inr (Or.inr (Or.inl ⟨F,inferInstance,inferInstance,m,⟨e.symm⟩⟩)))
  have hs := SimpleDegree.matrix_size (fun x : symplecticGroup (Fin m) F => x.val)
    Subtype.val_injective
  rw [Fintype.card_sum,Fintype.card_fin] at hs
  have hb : Nat.card (symplecticGroup (Fin m) F) ≤ 65536 := by
    refine hs.trans ?_
    by_cases h0 : m = 0
    · subst m; norm_num
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · exact (Nat.pow_le_pow_left (by omega : Nat.card F ≤ 3) _).trans (by norm_num)
    · exact (Nat.pow_le_pow_left (by omega : Nat.card F ≤ 2) _).trans (by norm_num)
  intro H _ S _ _ _ p hp
  refine Or.inr (Or.inr (Or.inr ?_))
  have hS := ((Nat.card_le_card_of_surjective p hp).trans H.card_le_card_group).trans hb
  exact (Real.log_le_self (Nat.cast_nonneg (Nat.card S))).trans
    ((Nat.cast_le.mpr hS).trans (by norm_num))

variable (n)

theorem listed_sp : OnFactors (symplecticGroup n F) ListedFactor := by
  let e := (reindex F (Fintype.equivFin n)).symm
  exact (listed_sp_fin F _).of_surjective e.toMonoidHom e.surjective

theorem listed_psp : OnFactors (PSp n F) ListedFactor :=
  (listed_sp n F).of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

#print axioms listed_sp
#print axioms listed_psp

end LogRank.ActualSymplectic
