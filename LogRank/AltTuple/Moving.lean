module
public import LogRank.Sections.Support
public import LogRank.Interaction.Clifford.Orthogonal
public import LogRank.UnitaryBasis

/-! Simultaneous nontriviality on a family of commuting perfect subgroups. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] {U : URep G ι}
  {L : Subgroup G} {v w : ι → ℂ}

/-- All invariant linear functionals vanish on this vector. -/
def Moving (U : URep G ι) (L : Subgroup G) (v : ι → ℂ) : Prop :=
  ∀ f : ι → ℂ, (∀ g ∈ L, f ᵥ* U.mat g = f) → f ⬝ᵥ v = 0

lemma Moving.difference {g : G} (h : g ∈ L) (v : ι → ℂ) :
    Moving U L (U.mat g *ᵥ v - v) := by
  intro f hf
  rw [dotProduct_sub,dotProduct_mulVec,hf g h,sub_self]

lemma Moving.preserve (hv : Moving U L v) {g : G} (h : g ∈ centralizer (L : Set G)) :
    Moving U L (U.mat g *ᵥ v - v) := by
  intro f hf
  rw [dotProduct_sub,dotProduct_mulVec,hv f hf,sub_zero]
  refine hv _ fun a ha => ?_
  rw [vecMul_vecMul,← map_mul,← mem_centralizer_iff.mp h a ha,map_mul,← vecMul_vecMul,hf a ha]

lemma Moving.translate (hv : Moving U L v) (g : G) {K : Subgroup G}
    (h : ∀ a ∈ L, g*a*g⁻¹ ∈ K) : Moving U K (U.mat g *ᵥ v) := by
  intro f hf
  rw [dotProduct_mulVec]
  refine hv _ fun a ha => ?_
  have hh := hf _ (h a ha)
  rw [vecMul_vecMul,← map_mul]
  conv_rhs => rw [← hh]
  rw [vecMul_vecMul,← map_mul,inv_mul_cancel_right]

lemma Moving.orthogonal (hv : Moving U L v) (hw : ∀ g ∈ L, U.mat g *ᵥ w = w) :
    star w ⬝ᵥ v = 0 := by
  refine hv _ fun g hg => ?_
  have he := congrArg star (hw g⁻¹ (L.inv_mem hg))
  rwa [star_mulVec,← U.inv,inv_inv] at he

lemma Moving.kill (hv : Moving U L v) {M : Matrix ι ι ℂ}
    (h : ∀ g ∈ L, M * U.mat g = M) : M *ᵥ v = 0 := by
  funext i
  exact hv (M i) fun g hg => congrArg (fun T : Matrix ι ι ℂ => T i) (h g hg)

lemma mat_nonzero (U : URep G ι) (hv : v ≠ 0) (g : G) : U.mat g *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have he := congrArg ((U.mat g⁻¹).mulVec) h
  rwa [mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec,mulVec_zero] at he

omit [DecidableEq ι] in
lemma independent_card {I : Type} [Fintype I] (e : I → ι → ℂ)
    (hn : ∀ i, e i ≠ 0) (hp : ∀ i j, i ≠ j → star (e i) ⬝ᵥ e j = 0) :
    Fintype.card I ≤ Fintype.card ι := by
  have hi : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (fun w => star (e i) ⬝ᵥ w) hc
    rw [dotProduct_sum,sum_eq_single i,dotProduct_smul,smul_eq_mul,dotProduct_zero] at h
    · exact (mul_eq_zero.mp h).resolve_right (mt dotProduct_star_self_eq_zero.mp (hn i))
    · intro j _ hj
      rw [dotProduct_smul,hp i j (Ne.symm hj),smul_zero]
    exact fun h => (h (mem_univ _)).elim
  simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank

variable [Fintype G] {H : Subgroup G} {A : Type} [Fintype A]

lemma projection_fixed (P : Table H A) (U : URep G ι) (a : A) {g : H}
    (hg : g ∈ (P.rep a).ker) : projection P U a * U.mat (g:G) = projection P U a := by
  have he : (P.rep a).mat g⁻¹ = 1 := ((P.rep a).mem_ker _).mp ((P.rep a).ker.inv_mem hg)
  rw [projection,Matrix.smul_mul,Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => ?_
  have hc : P.chi a (g⁻¹*x) = P.chi a x := by
    unfold Table.chi URep.chi
    rw [map_mul,he,Matrix.one_mul]
  change _ = P.chi a (g⁻¹*x) • U.mat ((g⁻¹*x:H):G)⁻¹
  rw [hc,H.coe_mul,H.coe_inv,_root_.mul_inv_rev,inv_inv,Matrix.smul_mul,← map_mul]

lemma some_projection (P : Table H A) (U : URep G ι) (hv : v ≠ 0) :
    ∃ a ∈ types P U, projection P U a *ᵥ v ≠ 0 := by
  by_contra! hh
  apply hv
  conv_lhs => rw [← one_mulVec v,← sum_projection_types P U]
  rw [sum_mulVec]
  exact sum_eq_zero hh

theorem moving_bound {s : Finset (Subgroup G)}
    (hc : Commutes s) (hper : ∀ L ∈ s, ⁅L,L⁆ = L)
    (hv : v ≠ 0) (ha : ∀ L ∈ s, Moving U L v) :
    (s.card:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  let H := Joined s
  let P := unitaryTable H
  obtain ⟨a,ha',hn⟩ := some_projection P U hv
  have hL : ∀ L ∈ s, Visible H.subtype (P.rep a) L := by
    intro L hL he
    apply hn
    refine (ha L hL).kill fun g hg => ?_
    have hmem : g ∈ H := le_joined hL hg
    exact projection_fixed P U a (g := ⟨g,hmem⟩) (he hg)
  have hp : 0 < P.dim a := P.pos a
  let _ : Nonempty (Fin (P.dim a)) := ⟨⟨0,hp⟩⟩
  have hk : H.subtype.ker ≤ (P.rep a).ker := by rw [ker_subtype]; exact bot_le
  have h := support_size (scalar P a) hk hc (range_subtype H) hper (Subset.rfl) hL
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast type_dim_le P U ha')) (by norm_num))

lemma indexed_bound {T : Type} [Fintype T] (K : T → Subgroup G)
    (hc : ∀ i j, i ≠ j → K i ≤ centralizer (K j : Set G))
    (hper : ∀ i, ⁅K i,K i⁆ = K i) (hv : v ≠ 0) (ha : ∀ i, Moving U (K i) v) :
    (Fintype.card T:ℝ) ≤ 4 * log (Fintype.card ι:ℝ) := by
  have hi : Function.Injective K := by
    intro i j he
    by_contra h
    have hb : K i ≤ ⊥ := by
      have ht := hc i j h
      rw [← he] at ht
      rw [← hper i,commutator_le]
      intro x hx y hy
      exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp (ht hy) x hx))
    apply hv
    have hh := (ha i).kill (M := 1) (by
      intro g hg
      rw [mem_bot.mp (hb hg),map_one,Matrix.one_mul])
    rwa [one_mulVec] at hh
  let s := univ.image K
  have hs : s.card = Fintype.card T := by rw [show s = _ from rfl,card_image_of_injective _ hi,card_univ]
  rw [← hs]
  apply moving_bound (U := U) _ _ hv
  · intro L hL
    obtain ⟨i,_,rfl⟩ := mem_image.mp hL
    exact ha i
  · intro L hL M hM h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hL
    obtain ⟨j,_,rfl⟩ := mem_image.mp hM
    exact hc i j (mt (congrArg K) h)
  · intro L hL
    obtain ⟨i,_,rfl⟩ := mem_image.mp hL
    exact hper i

end LogRank.AltTuple
