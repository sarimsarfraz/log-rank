module

public import LogRank.ScaleTransfer.RealRead
public import LogRank.ScaleTransfer.FilteredTest

/-! The fixed measurement first pairs the observed positions across the two inputs. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


open CubePower

variable {H G U : Type} [Fintype H] [Fintype G] [Fintype U] {s t b ℓ : ℕ}

def regroup (H G : Type) (ℓ s t : ℕ) :
    ((Fin ℓ → H × G) × ((Fin s → H) × (Fin t → G))) →
    (Fin (s+ℓ) → H) × (Fin (t+ℓ) → G) :=
  fun a => (Fin.append a.2.1 (fun i => (a.1 i).1),Fin.append a.2.2 (fun i => (a.1 i).2))

lemma regroup_power (ℓ s t : ℕ) (v : H → ℝ) (w : G → ℝ) :
    pullM (regroup H G ℓ s t) *ᵥ powerPair (s+ℓ) (t+ℓ) v w =
      prodVec (powR ℓ (prodVec v w)) (powerPair s t v w) := by
  rw [pullM_mul]
  funext a
  simp only [Function.comp_apply,regroup,powerPair,powR,prodVec]
  rw [Fin.prod_univ_add,Fin.prod_univ_add (a := t) (b := ℓ),prod_mul_distrib]
  simp only [Fin.append_left,Fin.append_right]
  ring

lemma filtered_kron (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (s t : ℕ) (v : H → ℝ) (w : G → ℝ) :
    (blockRoot L s ⊗ₖ blockRoot K t) *ᵥ powerPair s t v w = filteredPair L K s t v w :=
  kron_prod _ _ _ _

def measureMatrix (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix U (H × G) ℝ) (O : Mat (Fin ℓ → U)) (s t : ℕ) :=
  ((O * powM ℓ C) ⊗ₖ (blockRoot L s ⊗ₖ blockRoot K t)) * pullM (regroup H G ℓ s t)

lemma measure_powers (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix U (H × G) ℝ) (O : Mat (Fin ℓ → U))
    (s t : ℕ) (v : H → ℝ) (w : G → ℝ) :
    measureMatrix L K C O s t *ᵥ powerPair (s+ℓ) (t+ℓ) v w =
      prodVec (O *ᵥ powR ℓ (C *ᵥ prodVec v w)) (filteredPair L K s t v w) := by
  rw [measureMatrix,← mulVec_mulVec,regroup_power,kron_prod,filtered_kron,← mulVec_mulVec,powM_mul]

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]

theorem measurement (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix (∀ i, W i) (H × G) ℝ) (O : Mat (Fin ℓ → ∀ i, W i)) (s t : ℕ) :
    ∃ B : Matrix ((Fin ℓ → ∀ i, W i) × ((Fin (s+ℓ) → H) × (Fin (t+ℓ) → G)))
      ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) ℝ,
      ∀ v w, B *ᵥ powerPair (s+2*ℓ) (t+2*ℓ) v w =
        observable L K C O (s+ℓ) (t+ℓ) v w := by
  rw [show s+2*ℓ = (s+ℓ)+ℓ by omega,show t+2*ℓ = (t+ℓ)+ℓ by omega]
  exact ⟨measureMatrix L K C O (s+ℓ) (t+ℓ),measure_powers _ _ _ _ _ _⟩

end LogRank.ScaleTransfer.Coord
