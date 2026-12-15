module
public import LogRank.Alphabet.Group
public import LogRank.Alphabet.CoverSpec

/-! Code the two indices once, then reuse the chosen branch for all bit tests. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

open Products
variable {P : GroupProperty} {C : ℝ} {s t : ℕ}

lemma select {Z : Type} [Nonempty Z] (idx : X → Fin t)
    (F : Fin t → X → Y → Z) (h : ∀ i, ValueProtocol (F i) n) :
    ValueProtocol (fun x y => F (idx x) x y) (n + Nat.clog 2 t) := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    rw [show (fun x y => F (idx x) x y) = (fun _ _ => Classical.arbitrary Z) from
      funext fun x => isEmptyElim x]
    exact .leaf _ _
  | inr hx =>
    have : Nonempty (Fin t) := hx.map idx
    obtain ⟨e,d,hd⟩ := code (univ : Finset (Fin t))
      (by rw [card_univ,Fintype.card_fin] : (univ : Finset (Fin t)).card ≤ t)
    have he (i) := hd i (mem_univ i)
    simpa only [he] using ValueProtocol.send (fun x => e (idx x))
      (fun u => F (d u)) (fun _ => h _)

theorem cover (hC : 0 ≤ C) (closed : ProductClosed P) (h : RankBudget P (cost C)) :
    AlphabetCover P C := by
  intro G X Y _ _ a c l m t s h₁ h₂ b f hb
  obtain ⟨u,p,H,hpl,hH,hxa⟩ := h₁
  obtain ⟨v,q,K,hqm,hK,hyb⟩ := h₂
  obtain ⟨idx,A,hA⟩ := factorize (H := H) hxa
  obtain ⟨idy,B,hB⟩ := factorize (H := K) hyb
  obtain ⟨e,d,hd⟩ := code _ hb
  let R := recodedRank b (Matrix.of fun x y => f (x*y)).rank
  let L := cost C (R^(2*(l+m)))
  let M := Nat.clog 2 b * ⌊L⌋₊
  let F (i : Fin t) (j : Fin s) (x : X) (y : Y) :=
    f (u i * value (H i) (A i x) * (v j * value (K j) (B j y)))
  have br (i : Fin t) (j : Fin s) : ValueProtocol (F i j) M := by
    have ht (p' : Fin (Nat.clog 2 b)) :
        Protocol (fun x y => e (F i j x y) p') ⌊L⌋₊ := by
      let g : ℂ → Bool := fun z => e z p'
      have ha := (budget_branch (d := 2*(l+m)) (cost_mono hC) closed h
        (g ∘ f) (u i) (v j) (H i) (K j) (hH i) (hK j)
        (by specialize hpl i; specialize hqm j; omega)).precomp (A i) (B j)
      exact ha.mono (Nat.floor_mono (cost_mono hC (Nat.pow_le_pow_left (bit_rank hb g) _)))
    have he (x y) : d (e (F i j x y)) = F i j x y := hd _ (mem_image_of_mem _ (mem_univ _))
    simpa only [he] using protocol_bits (fun x y => e (F i j x y)) d ht
  refine ⟨M + Nat.clog 2 s + Nat.clog 2 t,?_,?_⟩
  · have hp (i : Fin t) : ValueProtocol (fun x y => F i (idy y) x y) (M + Nat.clog 2 s) :=
      (select idy (fun j y x => F i j x y) (fun j => (br i j).flip)).flip
    simp_rw [hA,hB]
    exact select idx (fun i x y => F i (idy y) x y) hp
  · rw [Nat.cast_add,Nat.cast_add]
    unfold alphabetCoverCost
    rw [← Nat.cast_pow]
    change (M:ℝ) + _ + _ ≤ _ + (Nat.clog 2 b:ℝ)*L
    have hm : (M:ℝ) ≤ (Nat.clog 2 b:ℝ)*L := round_cost (a := L) (exp_pos _).le _
    linarith

theorem real_cover (h : AlphabetCover P C) : RealAlphabetCover P C := by
  intro G X Y _ _ a c l m t s ha hc b f hb
  have h' : (univ.image (fun x => (f x:ℂ))).card ≤ b := by
    rw [show (fun x => (f x:ℂ)) = Complex.ofReal ∘ f from rfl,← image_image]
    exact card_image_le.trans hb
  obtain ⟨k,hk,hcost⟩ := h G X Y a c l m t s ha hc b _ h'
  let M := Matrix.of fun x y => f (x*y)
  change (k:ℝ) ≤ alphabetCoverCost C b (Complex.ofRealHom.mapMatrix M).rank l m t s at hcost
  rw [rank_complexify] at hcost
  exact ⟨k,hk.map Complex.re,hcost⟩

end LogRank.Alphabet
