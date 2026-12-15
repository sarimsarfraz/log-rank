module
public import LogRank.Heat.RowsPosterior
public import LogRank.Stretched.Eligible

/-! The same list works for every output index. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem erase_law (η : Law G) (I : Type) [Fintype I] [DecidableEq I] : EraseLaw η I :=
  fun i j t ht => Rows.F_given_erase η i j ht (t.2 j)

theorem prob_strong_list (η : Law G) (K : ℝ) (i j : I)
    (P : (I → G) → Finset G) {A : ℝ}
    (hP : ∀ x y, (∀ k, k ≠ i → x k = y k) → P x = P y) (hc : ∀ x, ((P x).card : ℝ) ≤ A)
    (hk : 1 ≤ K) :
    (Rows.draw η I).prob (fun t => i ∈ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∈ P t.1)
      ≤ A * K ^ (-(1/50:ℝ)) :=
  prob_strong_list_of η K i j P hP hc hk (erase_law η I)

theorem book_success (h : Scale d D (Fintype.card I) K L)
    (hm : ∀ a, η a ≤ 1/K) (hs : small η K d)
    (hb : WeakBound η K d) (j k : I) :
    (Rows.draw η I).prob (fun t => ¬ (book h hm j).admissible D K t.1 (t.2 k))
      ≤ exp (-L/4) := by
  apply le_trans _ (book_miss h hm hs hb (erase_law η I) j)
  let mark (P : Prop) : ℝ := if P then 1 else 0
  let f (x : I → G) (a : G) : ℝ := mark (¬ (book h hm j).admissible D K x a)
  rw [prob_E,prob_E]
  exact ((Rows.E_p η k f).trans (Rows.E_p η j f).symm).le

end LogRank.Stretched
