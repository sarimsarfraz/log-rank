module
public import LogRank.Alphabet.Monomial

/-! Rank after arbitrary row-wise recoding over a field. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

lemma interpolate (V : ι → Y → K) {f : Y → K}
    (hf : f ∈ Submodule.span K (Set.range V)) (h : K → K)
    (S : Finset K) (hs : ∀ y, f y ∈ S) (hn : S.card ≤ n+1) :
    (fun y => h (f y)) ∈ space V n := by
  let w (v : K) := h v / ∏ z ∈ S.erase v, (v-z)
  have he : (fun y => h (f y)) =
      ∑ v ∈ S, w v • ∏ z ∈ S.erase v, (f - z • (1 : Y → K)) := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,Finset.prod_apply,Pi.sub_apply,Pi.one_apply,
      smul_eq_mul,mul_one]
    rw [sum_eq_single_of_mem (f y) (hs y)]
    · have hd : (∏ z ∈ S.erase (f y), (f y - z)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1)
      exact (div_mul_cancel₀ (h (f y)) hd).symm
    · intro v _ hv
      rw [prod_eq_zero (mem_erase.mpr ⟨hv.symm,hs y⟩) (sub_self _),mul_zero]
  rw [he]
  refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
  exact nested V (by rw [card_erase_of_mem hv]; omega : (S.erase v).card ≤ n) (shifts V hf _)

/-- The set of allowed values and the recoding map can both depend on the row. -/
theorem recode [Fintype X] [Fintype Y] (A : Matrix X Y K) (h : X → K → K)
    (S : X → Finset K) (hs : ∀ x y, A x y ∈ S x) (hn : ∀ x, (S x).card ≤ n+1) :
    (Matrix.of fun x y => h x (A x y)).rank ≤ Nat.choose (A.rank+n) n := by
  obtain ⟨ι,b,hb,he,hli⟩ := exists_linearIndependent' K A.row
  let : Fintype ι := Fintype.ofInjective b hb
  have hc : Fintype.card ι = A.rank := by
    rw [rank_eq_finrank_span_row,← he]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [rank_eq_finrank_span_row,← hc]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) (dimension (A.row ∘ b) n)
  rintro _ ⟨x,rfl⟩
  have hx : A.row x ∈ Submodule.span K (Set.range (A.row ∘ b)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self x)
  exact interpolate _ hx (h x) (S x) (hs x) (hn x)

lemma complexify [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    (M.map Complex.ofReal).rank = M.rank := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact (Nat.eq_zero_of_le_zero (by simpa using rank_le_card_height (M.map Complex.ofReal))).trans
        (Nat.eq_zero_of_le_zero (by simpa using rank_le_card_height M)).symm
  | inr h =>
    obtain ⟨x⟩ := h
    cases isEmpty_or_nonempty Y with
    | inl h =>
      exact (Nat.eq_zero_of_le_zero (by simpa using rank_le_card_width (M.map Complex.ofReal))).trans
          (Nat.eq_zero_of_le_zero (by simpa using rank_le_card_width M)).symm
    | inr h =>
      obtain ⟨y⟩ := h
      let A := M.submatrix (Prod.fst : X × Y → X) (Prod.snd : X × Y → Y)
      let B := Complex.ofRealHom.mapMatrix A
      have h₁ : A.rank = M.rank := le_antisymm (rank_submatrix_le M _ _)
        (rank_submatrix_le A (fun i => (i,y)) (fun j => (x,j)))
      have h₂ : B.rank = (M.map Complex.ofReal).rank :=
        le_antisymm (rank_submatrix_le (M.map Complex.ofReal) (Prod.fst : X × Y → X) (Prod.snd : X × Y → Y))
          (rank_submatrix_le B (fun i => (i,y)) (fun j => (x,j)))
      exact h₂.symm.trans ((rank_complexify A).trans h₁)

theorem binary [Fintype X] [Fintype Y] (A : Matrix X Y ℂ) (h : ℂ → Bool)
    (S : Finset ℂ) (hs : ∀ x y, A x y ∈ S) (hn : S.card ≤ n+1) :
    (Matrix.of fun x y => sign (h (A x y))).rank ≤ Nat.choose (A.rank+n) n := by
  rw [← complexify]
  exact recode A (fun _ z => (sign (h z) : ℂ)) (fun _ => S) hs (fun _ => hn)

lemma card_le [Fintype ι] (n : ℕ) : Fintype.card (Sym ι n) ≤ Fintype.card ι ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p : ι × Sym ι n → Sym ι (n+1) := fun i => Sym.cons i.1 i.2
    have hp : Function.Surjective p := by
      intro s
      obtain ⟨i,hi⟩ := s.exists_mem
      obtain ⟨t,rfl⟩ := Sym.exists_cons_of_mem hi
      exact ⟨(i,t),rfl⟩
    refine (Fintype.card_le_of_surjective p hp).trans ?_
    rw [Fintype.card_prod,pow_succ']
    exact Nat.mul_le_mul_left _ ih

lemma choose_le (r n : ℕ) : Nat.choose (r+n) n ≤ (r+1)^n := by
  have h := card_le (ι := Fin (r+1)) n
  rwa [Sym.card_sym_eq_choose,Fintype.card_fin,Nat.add_right_comm r 1 n,Nat.add_sub_cancel] at h

end LogRank.Alphabet
