module
public import LogRank.MixedAnd.PrivateDegree

/-! Equivalence of the signed and zero-one definitions of product degree. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset
open scoped Classical

variable {I : Type} {T : I → Type} {d : ℕ} {f : (∀ i, T i) → Bool}

/-- A degree bound on the sign-valued function. -/
def SignDegree (f : (∀ i, T i) → Bool) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (g : Fin m → (∀ i, T i) → ℝ),
    (∀ z, sign (f z) = ∑ j, g j z) ∧
    ∀ j, ∃ S : Finset I, S.card ≤ d ∧
      ∀ u v, (∀ i ∈ S, u i = v i) → g j u = g j v

private lemma affine {F : (∀ i, T i) → ℝ} {m : ℕ}
    (g : Fin m → (∀ i, T i) → ℝ) (a c : ℝ)
    (h : ∀ z, F z = a + c*∑ j, g j z)
    (hd : ∀ j, ∃ S : Finset I, S.card ≤ d ∧
      ∀ u v, (∀ i ∈ S, u i = v i) → g j u = g j v) :
    ∃ (n : ℕ) (r : Fin n → (∀ i, T i) → ℝ), (∀ z, F z = ∑ j, r j z) ∧
      ∀ j, ∃ S : Finset I, S.card ≤ d ∧
        ∀ u v, (∀ i ∈ S, u i = v i) → r j u = r j v := by
  refine ⟨m+1,Fin.cons (fun _ => a) (fun i z => c * g i z),fun z => ?_,?_⟩
  · rw [Fin.sum_univ_succ,h,mul_sum]
    simp
  intro j
  cases j using Fin.cases with
  | zero => exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  | succ j =>
    obtain ⟨S,hs,hg⟩ := hd j
    refine ⟨S,hs,fun u v hu => ?_⟩
    simp [hg u v hu]

theorem sign_degree_iff : SignDegree f d ↔ Degree f d := by
  constructor
  · rintro ⟨m,g,he,hg⟩
    refine affine (F := fun z => bit (f z)) g (1/2) (1/2) (fun z => ?_) hg
    rw [← he]
    cases f z <;> norm_num [bit,sign]
  rintro ⟨m,g,he,hg⟩
  refine affine (F := fun z => sign (f z)) g (-1) 2 (fun z => ?_) hg
  rw [← he]
  cases f z <;> norm_num [bit,sign]

end LogRank.PrivateDegree
