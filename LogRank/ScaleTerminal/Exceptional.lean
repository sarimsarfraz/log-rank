module
public import LogRank.ScaleTerminal.Refresh

/-! A single large support for all target components and coefficient maps. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


open Stretched

variable {X I Q : Type} [Fintype X] [Fintype I] [Fintype Q] {μ : Law X}
  {b : Pass} {ζ ε : ℝ} {B : Pool X} {F : Collection X}

lemma forall_bound (μ : Law X) (P : I → X → Prop) {C r : ℝ}
    (hc : (Fintype.card I:ℝ) ≤ C) (hr : 0 ≤ r)
    (h : ∀ i, μ.prob (fun x => ¬P i x) ≤ r) :
    μ.prob (fun x => ¬∀ i, P i x) ≤ C*r := by
  refine (prob_mono_on μ (Q := fun x => ∃ i ∈ univ, ¬P i x) ?_).trans
    ((prob_union_le μ univ (fun i x => ¬P i x) (fun i _ => h i)).trans ?_)
  · intro x _ hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact ⟨i,mem_univ _,hi⟩
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right hc hr

namespace Entry
variable (E : Entry B F.Z)

def output (i : F.L) : Matrix (F.U i) (E.Space × E.H) ℝ :=
  component (F := F) i * E.A

def Keep (b : Pass) (i : F.L) (t : E.Choice b) := (∑ j, Bin.index (t j)) ≤ F.level i

def Controlled (μ : Law X) (b : Pass) (ζ : ℝ)
    (i : F.L) (t : E.Choice b) (x : X) : Prop :=
  ¬ E.Keep b i t → ∀ v : E.H → ℝ, vnorm v ≤ 1 →
    vnorm (E.output i *ᵥ prodVec (E.chunk μ b t x) v) ≤ ζ

variable {E}

omit [Fintype X] in
lemma output_op (he : E.Valid b) (i : F.L) : Op (E.output i) b.raw :=
  (component_op (F := F) i).on_left he.op

omit [Fintype X] in
lemma output_dim (h : b.Tail ζ ε) (hz : (Fintype.card F.Z:ℝ) ≤ b.z) (i : F.L) :
    (Fintype.card (F.U i):ℝ) ≤ b.s.K^b.s.D := by
  have hi : Function.Injective (Sigma.mk i : F.U i → F.Z) :=
    fun _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp e).2
  exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi)).trans (hz.trans h.output)

lemma controlled_prob (h : b.Tail ζ ε) (hb : B.Valid μ b) (hr : B.Regular μ b)
    (hf : F.Valid μ b.s.T b.n b.W) (hz : (Fintype.card F.Z:ℝ) ≤ b.z)
    (he : E.Valid b) (hs : E.Regular μ b) (i : F.L) (t : E.Choice b) :
    μ.prob (fun x => ¬ E.Controlled μ b ζ i t x) ≤ exp (-(b.s.K^(b.rankRate/2))) := by
  by_cases ht : E.Keep b i t
  · have hn : (fun x => ¬ E.Controlled μ b ζ i t x) = (fun _ : X => False) := by
      funext x
      simp [Controlled,ht]
    rw [hn]
    simp [Law.prob, (Real.exp_pos _).le]
  have hd := discard_prob (u := fun x j => B.part μ b (E.label j) (t j) x) h t
    he.slots (hf.dim i) (lt_of_not_ge ht) (dim h hb he) he.last (output_dim h hz i)
    (fun x hx j => Pool.unit_part hb _ _ x hx) (fun j => Pool.scalar_part hr _ _)
    (fun j => Pool.spread_part hb _ _) (scalar_chunk hs t) (output_op he i)
  refine le_trans (prob_mono_on μ ?_) hd
  intro x _ hx
  unfold Controlled at hx
  push Not at hx
  exact hx.2

end Entry

variable {E : Q → Entry B F.Z}

lemma support (h : b.Tail ζ ε) (hb : B.Valid μ b) (hr : B.Regular μ b)
    (hf : F.Valid μ b.s.T b.n b.W) (hz : (Fintype.card F.Z:ℝ) ≤ b.z)
    (he : ∀ q, (E q).Valid b) (hs : ∀ q, (E q).Regular μ b) (hq : Fintype.card Q ≤ b.n+2) :
    ∃ ν, Shift μ ν (log 2) ∧ ∀ x, 0 < ν x →
      B.Heavy μ b ζ x ∧ ∀ q i t, (E q).Controlled μ b ζ i t x := by
  have hc : (Fintype.card Q:ℝ) ≤ 10*(b.n+2:ℝ) := by
    exact_mod_cast (by omega : Fintype.card Q ≤ 10*(b.n+2))
  have hw := b.hw
  have hN := Numeric.count b
  have hl : μ.prob (fun x => ¬∀ q i t, (E q).Controlled μ b ζ i t x) ≤ 1/4 := by
    refine le_trans (forall_bound μ _ hc (r := b.W*(b.count*exp (-(b.s.K^(b.rankRate/2)))))
      (by positivity) fun q => forall_bound μ _ hf.count (by positivity) fun i =>
      forall_bound μ _ (Numeric.choices b (he q).slots) (by positivity)
        (Entry.controlled_prob h hb hr hf hz (he q) (hs q) i)) ?_
    simpa only [mul_assoc] using h.all
  apply retain_half
  refine le_trans (prob_mono_on μ ?_) ((prob_or μ _ _).trans
    ((add_le_add (Pool.heavy_prob h hb hr) hl).trans (by norm_num)))
  exact fun _ _ hx => not_and_or.mp hx

end LogRank.ScaleTerminal
