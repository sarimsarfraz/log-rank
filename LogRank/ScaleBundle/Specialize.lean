module

public import LogRank.ScaleTransfer.Fixed

/-!
# A single unconstrained output recovers the Hilbert norm
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

local instance (priority := high) singleDecidable : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

namespace Single

variable {U W V : Type} [Fintype U] [Fintype W] [Fintype V] {R : ℝ}

/-- With no observations, admissibility is just membership in the unit ball. -/
def plain (U : Type) : Gauge U where
  J := Empty
  E := fun _ => Empty
  B := fun i => i.elim

lemma plain_adm {u : U → ℝ} (hu : vnorm u ≤ 1) : (plain U).adm u :=
  ⟨hu,fun j => Empty.elim j⟩

lemma plain_size (U : Type) : logCard (plain U).J ≤ 2 := by
  change Real.log (2+(Fintype.card Empty:ℝ)) ≤ 2
  simp only [Fintype.card_empty,Nat.cast_zero,add_zero]
  exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

omit [Fintype W] in
lemma only_product {𝕜 : Type} [CommMonoid 𝕜] (z : (Unit → W) → 𝕜) :
    product (W := fun _ : Unit => W) (fun _ w => z (fun _ => w)) = z := by
  funext x
  have hx : (fun _ : Unit => x ()) = x := by funext i; cases i; rfl
  simp [product,hx]

lemma single_test (z : (Unit → W) → ℝ) (r : ℝ) :
    Tests (W := fun _ : Unit => W) (plain _) (lift z) r ↔ vnorm z ≤ r := by
  rw [← cnorm_lift]
  constructor
  · intro h
    apply cnorm_dual_bound
    intro u hu
    rw [dotProduct_comm]
    have hu' : (plain _).admC u := ⟨hu,fun j => Empty.elim j⟩
    rw [← only_product u] at hu' ⊢
    exact h _ hu'
  intro h _ hw
  exact (cs _ _).trans ((mul_le_of_le_one_left (cnorm_nn _) hw.1).trans h)

lemma space : Hilbert (W := fun _ : Unit => W) (plain _) (plain U) :=
  ⟨fun _ => plain_adm,single_test⟩

lemma rows (A : Matrix W V ℝ) (z : V → ℝ) :
    vnorm (A.submatrix (Equiv.funUnique Unit W) id *ᵥ z) = vnorm (A *ᵥ z) := by
  rw [← cnorm_lift,← cnorm_lift (A *ᵥ z)]
  exact cnorm_comp (lift (A *ᵥ z)) (Equiv.funUnique Unit W)

end Single

open Single

theorem specialize_linear {c C : ℝ} {L : ℕ}
    (p : ParameterChoice selectionPower c C L) (h : Fixed) : LinearTransfer C L := by
  intro X V U W _ _ _ _ K D R e τ hk hd hr he he' ht ht' hl hv hu _ μ A v y hA hs
  obtain ⟨d,S,u,r,hd'⟩ := p.2 hk hd hr he he' ht ht' hl
  let B := A.submatrix (Equiv.funUnique Unit W) id
  have hb : Bound B R := fun z => (rows A z).trans_le (hA z)
  have ho : Operators (W := fun _ : Unit => W) (plain _) (plain U) B K D R S :=
    ⟨hv,hu,(plain_size _).trans r.two,(plain_size _).trans r.two,hb,
      fun j => Empty.elim j,fun j => Empty.elim j⟩
  let z := fun x => B *ᵥ prodVec (v x) (y x)
  let w := fun (x : X) (_ : Unit) (i : W) => unitReal (z x) (fun _ => i)
  obtain ⟨b,hb',hm⟩ := h (μ := μ) (v := v) (y := y) (w := w) r ho (.inr space)
    (fun x hx => by
      obtain ⟨hx₁,hx₂,hx₃⟩ := hs x hx
      refine ⟨hx₁,plain_adm hx₂,?_⟩
      unfold w
      rw [only_product]
      refine ⟨plain_adm (unitReal_norm _),?_⟩
      change τ ≤ |unitReal (z x) ⬝ᵥ z x|
      rw [dotProduct_comm,unitReal_pair,abs_of_nonneg (vnorm_nn _)]
      exact hx₃.trans_eq (rows A _).symm)
  refine ⟨b,hb'.1,hm.trans_le (μ.prob_mono fun x hx => ?_)⟩
  rw [Pass,single_test,not_le] at hx
  exact hd'.trans_lt (hx.trans_eq (rows A _))

#print axioms specialize_linear

end LogRank.ScaleTransfer.Coord
