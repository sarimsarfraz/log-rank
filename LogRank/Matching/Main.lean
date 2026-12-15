module
public import LogRank.Matching.Cubic
public import LogRank.MatchingTriple.Main
public import LogRank.MatchingScore.Main
public import LogRank.MatchingCover.Application

/-! Unconditional compression, affine evaluation and Boolean row-polytope protocols. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}


open MatchingCover
variable {b : ℕ} [Fintype V] [Fintype E]

theorem rainbow_bound : TripleBound := triple_bound cubic_bound

theorem certificates (G : Network V E) : Certificates G := by
  intro b f M hf hm
  exact certificate_three (polytope G) hf hm

theorem representatives (G : Network V E) :
    ∃ K : Finset E, K.card ≤ 40*(rank G)^5 + 2*rank G + 1 ∧
      ∀ e, (∃ M, IsPerfect G M ∧ e ∈ M) →
        ∃ j ∈ K, ∀ M, IsPerfect G M → (e ∈ M ↔ j ∈ M) := by
  obtain ⟨K,hk,_,hr⟩ := Compression.precise G rainbow_bound
  refine ⟨K,hk,?_⟩
  rintro e ⟨M,hM,hm⟩
  obtain ⟨j,hj,he⟩ := hr e ⟨⟨M,hM⟩,hm⟩
  exact ⟨j,hj,fun N hN => he ⟨N,hN⟩⟩

/-- Alice holds a perfect matching. Bob holds an integer-valued affine score.
Both players learn its value. -/
theorem evaluation (G : Network V E) :
    ValueProtocol (fun (M : Perfect G) (f : Objective G b) => f.val M.val)
      (2904*b^2*(Nat.clog 2 (2+dim G))^2) := by
  by_cases hb : 1 ≤ b
  · exact MatchingCover.evaluation rainbow_bound G (certificates G) hb
  obtain rfl : b = 0 := by omega
  have he : (fun (M : Perfect G) (f : Objective G 0) => f.val M.val) =
      fun _ _ => (0 : Fin 1) := funext fun _ => funext fun _ => Fin.ext (by omega)
  rw [he]
  exact .leaf _ _

/-- Bob may equivalently hold a real affine functional with values in the
public integer interval on all perfect matchings. -/
theorem affine_evaluation (G : Network V E) :
    ValueProtocol (fun (M : Perfect G) (F : RealObjective G b) => F.val (vec M.val))
      (2904*b^2*(Nat.clog 2 (2+dim G))^2) := by
  by_cases hb : 1 ≤ b
  · exact MatchingCover.affine_evaluation rainbow_bound G (certificates G) hb
  obtain rfl : b = 0 := by omega
  have he : (fun (M : Perfect G) (F : RealObjective G 0) => F.val (vec M.val)) =
      fun _ _ => (0 : ℝ) := by
    funext M F
    obtain ⟨i,hi⟩ := F.property M.val M.property
    have hi0 : i = 0 := Fin.ext (by omega)
    simpa [hi0] using hi.symm
  rw [he]
  exact .leaf _ _

variable [Fintype X] [Fintype Y]

theorem boolean_rows (G : Network V E) (f : X → Y → Bool)
    (h : HullModel G f bit) :
    Protocol f (2904*(Nat.clog 2 (2+matrixRank f))^2) :=
  MatchingCover.boolean_rows rainbow_bound G (certificates G) f h

theorem sign_rows (G : Network V E) (f : X → Y → Bool)
    (h : HullModel G f sign) :
    Protocol f (2904*(Nat.clog 2 (2+matrixRank f))^2) :=
  MatchingCover.sign_rows rainbow_bound G (certificates G) f h

end LogRank.Matching
