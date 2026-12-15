module
public import LogRank.AltChart.Slots

/-! The width of a single restricted type embedding. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Charts GroupEntropy Interaction.Clifford AltSlots Matrix Real
open scoped Matrix

variable [Fintype I] [Finite T] [Fintype H]
  {p : T →* Alt I α} {k : T →* H} {S : Marks I α}
  {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  {N : Subgroup H} [N.Normal] {P : Table N A} {U : URep H ι} {u : A}
  (C : Copies P U u)

section
variable {μ κ : Type} [Fintype μ]

def columnMap (D : μ → Matrix ι κ ℂ) (j : μ) :
    Matrix μ μ ℂ →ₗ[ℂ] Matrix ι κ ℂ where
  toFun F := ∑ i, F i j • D i
  map_add' x y := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' c x := by simp only [RingHom.id_apply,Matrix.smul_apply,smul_smul,smul_sum,smul_eq_mul]

end

variable [Fintype G] {a : G → T}

theorem rectangular {e : ℕ} (he : 0 < e) (hm : 2 ≤ Fintype.card α)
    (hk : Function.Injective k) (hp : Function.Surjective p)
    (hker : ∀ t, p t = 1 → k t ∈ N)
    (hu : u ∈ types P U) (hf : Fixed P u ((away p S).map k))
    (hs : mass S ≤ 2 * log e) (ha : Tracks p a charge)
    (hsmall : 10^4 * (1 + log (P.multiplicity (U.restrict N) u:ℝ))^2 ≤ (Fintype.card α:ℝ))
    (hsize : ∀ i, Fintype.card α ≤ 2 * (S i)ᶜ.card)
    (j : Fin (P.multiplicity (U.restrict N) u)) :
    Width (fun x => U.mat (k (a x)) * C.J j)
      ((e * P.multiplicity (U.restrict N) u)^40962) := by
  let b := P.multiplicity (U.restrict N) u
  have hl : 0 ≤ log (b:ℝ) := log_natCast_nonneg b
  have hs' (i) : 10 + 40 * log (b:ℝ) ≤ ((S i)ᶜ.card:ℝ) := by
    have hh : (Fintype.card α:ℝ) ≤ 2 * ((S i)ᶜ.card:ℝ) := by exact_mod_cast hsize i
    change 10^4*(1+log (b:ℝ))^2 ≤ _ at hsmall
    nlinarith only [hl,hsmall,hh,sq_nonneg (log (b:ℝ))]
  have h5 (i) : 5 ≤ (S i)ᶜ.card := by
    have h5' : (5:ℝ) ≤ (S i)ᶜ.card := by linarith only [hl,hs' i]
    exact_mod_cast h5'
  obtain ⟨V,hV⟩ := descend C hk hp hker hu hf h5 hs'
  have hb : 0 < Fintype.card (Fin b) := by
    rw [Fintype.card_fin]
    exact (mem_types P U u).mp hu
  have hsmall' : 10^4 * (1+log (Fintype.card (Fin b):ℝ))^2 ≤ (Fintype.card α:ℝ) := by
    rw [Fintype.card_fin]
    exact hsmall
  let M t := U.mat (k t) * C.J j
  let O t := columnMap (fun i => U.mat (k t) * C.J i) j
  have h (t : T) (s : away p S) : M (t * s.val) = O t (V.mat (project p S s)) := by
    unfold M
    rw [map_mul,map_mul,Matrix.mul_assoc,hV,Matrix.mul_sum]
    simp only [Matrix.mul_smul,O,columnMap,LinearMap.coe_mk,AddHom.coe_mk]
  have ht := width he hm hs ha V hb hsmall' hsize M O h
  rw [Fintype.card_fin] at ht
  exact ht

end LogRank.AltChart
