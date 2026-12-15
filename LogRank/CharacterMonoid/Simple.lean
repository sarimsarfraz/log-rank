module
public import LogRank.Interaction.Tensor.Decoder

/-!
# Irreducible products of characters

A tensor product with only scalar endomorphisms passes that property
to each factor. In particular, a reducible partial product cannot
become irreducible on multiplying by another character.
-/

@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}


section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {U : URep G ι} {V : URep G κ}

omit [Fintype G] [Nonempty ι] in
theorem tensor_left (h : (U.tensor V).Scalar) : U.Scalar := by
  intro M hM
  rw [URep.mem_inter_iff] at hM
  obtain ⟨z,hz⟩ := h (M ⊗ₖ (1 : Matrix κ κ ℂ))
    ((URep.mem_inter_iff _ _ _).mpr fun g =>
      (Tensor.tensor_inter _ g ‹Nonempty κ›).mpr (hM g))
  let k := Classical.arbitrary κ
  refine ⟨z,?_⟩
  ext i j
  have eq := congrArg (fun N => N (i,k) (j,k)) hz
  simpa [Matrix.one_apply] using eq

theorem simple_char (P : Table G A) :
    U.Scalar ↔ ∃ a, P.chi a = U.chi := by
  rw [Tensor.irreducible_iff]
  refine ⟨Clifford.exists_label P U,?_⟩
  rintro ⟨a,he⟩
  rw [← he]
  simpa using P.orth a a

end

theorem product_iff {a b : A} :
    ((P.rep a).tensor (P.rep b)).Scalar ↔ ∃ c, P.chi c = P.chi a * P.chi b := by
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  rw [simple_char P]
  simp only [show ((P.rep a).tensor (P.rep b)).chi = P.chi a * P.chi b from
    funext fun g => URep.chi_tensor _ _ g]

theorem partial_product {a b c d : A} (he : P.chi d = P.chi a * P.chi b * P.chi c) :
    ∃ e, P.chi e = P.chi a * P.chi b := by
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  let : NeZero (P.dim c) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos c)⟩
  apply product_iff.mp
  apply tensor_left (V := P.rep c)
  apply (simple_char P).mpr
  exact ⟨d,he.trans (funext fun g => by simp only [Pi.mul_apply,URep.chi_tensor])⟩

end LogRank.CharacterMonoid
