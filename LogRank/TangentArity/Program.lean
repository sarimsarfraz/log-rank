module
public import LogRank.TangentArity.SlotTrace

/-! The three estimates on the program matrix at a fixed likelihood level. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  {u : Signal μ I} {m L : ℕ} {U P r t k D R C : ℝ} {l : Outcome U} {S : Finset (Option (Fin m))}

lemma program_op (u : Signal μ I) (S : Finset (Option (Fin m))) (hl : exp (score l) ≤ P) :
    Op (program u S l) P := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension u.ensemble.state)
  exact view_op ((Op.push (splitAtSet I S).injective).on_left ((level_op _ _).mono hl))
    hd le_rfl

lemma program_row (u : Signal μ I) (hl : exp (score l) ≤ P)
    (hr : (Fintype.card I:ℝ)^S.card * P^2 ≤ r*Fintype.card I) :
    RowCap (program u S l) r := by
  refine view_cap ((Op.push (splitAtSet I S).injective).on_left ((level_op _ _).mono hl))
    (Nat.cast_pos.mpr (dimension u.ensemble.state)) ?_
  rw [word_card,Nat.cast_pow]
  exact hr

theorem program_flat (hu : u.ensemble.Isotropic 2) (hl : l ≠ 0) (hs : S.card = 1) :
    Flat (u.copies m) (program u S l) 2 := by
  let a := u.copies m
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (dimension u.ensemble.state)
  obtain ⟨F,G,_,hg,_,he⟩ := factorization u a hl
  rw [← plainOne_eq] at hg
  have hx := single (d:=d) (A:=push (splitAtSet I S) * level (u.prod a).ensemble.state l)
    (root_cov u a) hd (slot_bound hu hs) hg (by
      rw [Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc])
  have hd' : d * (2/(Fintype.card I:ℝ)) = 2 := by change d * (2/d) = 2; field_simp
  rwa [hd'] at hx

theorem program_energy (hu : u.ensemble.Isotropic 2) (hl : l ≠ 0)
    {J : Mat (I × Words I S)} (h : Window J t)
    (g : PencilParams I (Words I S) (Fintype.card I) k t D R L)
    (hop : Operator C L) (hc : Scalar μ k 1 u.v) :
    μ.E (fun x => vnorm (project J (program u S l) *ᵥ (u.copies m).v x)^2) ≤
      (2*multiplier C D 1)^2 + (Fintype.card I:ℝ) * exp (-(k^(1/2:ℝ))) := by
  let a := u.copies m
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension u.ensemble.state)
  obtain ⟨F,G,hf,_,he,_⟩ := factorization u a hl
  refine h.energy g hop hc (iso_spread hu) (by positivity) (by exact le_of_eq (by field_simp))
    (hf.comp (Op.push (splitAtSet I S).injective)) (root_cov u a) hd (anchor_op a) ?_
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc]

end LogRank.TangentArity.Cut
