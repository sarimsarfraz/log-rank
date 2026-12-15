module

public import LogRank.ScaleSample.Separated

/-!
# A finite net for an arbitrary family of signals
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {Θ V M : Type} [Fintype V] [Fintype M] {S ε : ℝ}

namespace Packing

variable {v : Θ → V → ℝ} {A : M → Mat V} {B : Finset Θ}

omit [Fintype M] in
lemma Separated.extend (hb : Separated v A ε B) (θ : Θ)
    (hθ : ¬∃ y ∈ B, ∀ m, |quad (A m) (v θ) - quad (A m) (v y)| ≤ ε) :
    Separated v A ε (insert θ B) := by
  intro x hx y hy h
  rcases mem_insert.mp hx with rfl|hxb <;> rcases mem_insert.mp hy with rfl|hyb
  · rfl
  · exact (hθ ⟨y,hyb,h⟩).elim
  · exact (hθ ⟨x,hxb,fun m => (abs_sub_comm _ _).trans_le (h m)⟩).elim
  exact hb x hxb y hyb h

end Packing

open Packing

/-- A net in the maximum distance of the prescribed quadratic
measurements. There is no finiteness assumption on the parameter set. -/
theorem finite_packing (v : Θ → V → ℝ) (A : M → Mat V) (hS : 100 ≤ S) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hu : ∀ θ, vnorm (v θ) ≤ 1) (hA : ∀ m, Small (A m)) :
    ∃ B : Finset Θ, log (2 + (B.card : ℝ)) ≤ S^10 ∧
      ∀ θ, ∃ θ' ∈ B, ∀ m, |quad (A m) (v θ) - quad (A m) (v θ')| ≤ ε := by
  let C : Set ℕ := {n | ∃ B, Separated v A ε B ∧ B.card = n}
  have hc : C.Nonempty := ⟨0,∅,by simp [Separated],card_empty⟩
  have hb : BddAbove C := by
    refine ⟨⌈exp (S^10)⌉₊,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    have hh := (log_le_iff_le_exp (by positivity)).mp (hB.bound hS he hv ha hu hA)
    exact Nat.cast_le.mp (le_trans (by linarith only [hh] : (B.card:ℝ) ≤ exp (S^10))
      (Nat.le_ceil _))
  obtain ⟨B,hB,heq⟩ := Nat.sSup_mem hc hb
  refine ⟨B,hB.bound hS he hv ha hu hA,?_⟩
  intro θ
  by_contra hθ
  have hn : θ ∉ B := by
    intro hh
    have hs : 0 < S := by linarith
    have hp : 0 ≤ ε := (by positivity : 0 ≤ 1/S).trans he
    exact hθ ⟨θ,hh,fun _ => by simpa only [sub_self,abs_zero] using hp⟩
  have hint : (insert θ B).card ≤ sSup C :=
    le_csSup hb ⟨insert θ B,hB.extend θ hθ,rfl⟩
  rw [card_insert_of_notMem hn,← heq] at hint
  omega

#print axioms finite_packing

end LogRank.ScaleTransfer.Coord
