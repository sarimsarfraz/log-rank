module

public import LogRank.Interaction.Clifford.Inertia
public import LogRank.Interaction.Clifford.Size

/-!
# Spectra over an abelian quotient

For a surjection π from H onto an abelian group N, quotient characters
are one-dimensional types. If ker π acts trivially, these are all the
types. A transported conjugation action on N acts dually on the spectrum.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G A ι N : Type} [Group G] [Fintype G] {H : Subgroup G}
  [Fintype A] [Fintype ι] [DecidableEq ι] [AddCommGroup N] [Fintype N]
  (P : Table H A) (π : H →* Multiplicative N) (W : URep G ι)

def Factors : Prop := ∀ h : H, π h = 1 → W.mat (h:G) = 1

def spectrum : Finset (AddChar N ℂ) :=
  univ.filter fun x => twist P π x P.triv ∈ types P W

@[simp] theorem mem_spectrum (x : AddChar N ℂ) :
    x ∈ spectrum P π W ↔ twist P π x P.triv ∈ types P W := by simp [spectrum]

theorem spectrum_card (hπ : Function.Surjective π) :
    (spectrum P π W).card ≤ Fintype.card ι := by
  refine le_trans ?_ (types_card P W)
  exact card_le_card_of_injOn (fun x => twist P π x P.triv)
    (fun x hx => (mem_spectrum P π W x).mp hx) (distinct_twists P π hπ).injOn

def spectral (x : AddChar N ℂ) : Matrix ι ι ℂ := projection P W (twist P π x P.triv)

theorem spectral_eq (x : AddChar N ℂ) :
    spectral P π W x = (1 / (Fintype.card H:ℂ)) •
      ∑ h : H, x (π h).toAdd • W.mat (h:G)⁻¹ := by
  simp [spectral,projection,P.dim_triv,P.chi_triv]

theorem spectral_ne (x : AddChar N ℂ) : spectral P π W x ≠ 0 ↔ x ∈ spectrum P π W := by
  rw [spectral,projection_ne_iff,mem_spectrum]

theorem spectral_mul (x : AddChar N ℂ) (h : H) :
    W.mat (h:G) * spectral P π W x = x (π h).toAdd • spectral P π W x := by
  rw [spectral_eq,Matrix.mul_smul,smul_comm (x _) (1 / _),Matrix.mul_sum]
  apply congrArg ((1 / (Fintype.card H:ℂ)) • ·)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun k => ?_
  change _ = x (π h).toAdd • x (π (k*h⁻¹)).toAdd • W.mat ((k*h⁻¹:H):G)⁻¹
  rw [Matrix.mul_smul,← map_mul,H.coe_mul,H.coe_inv,mul_inv_rev,inv_inv,smul_smul]
  congr 1
  change x.toMonoidHom (π k) = x.toMonoidHom (π h) * x.toMonoidHom (π (k*h⁻¹))
  rw [mul_comm,← map_mul,← map_mul,inv_mul_cancel_right]

theorem spectral_eigen {x : AddChar N ℂ} (hx : x ∈ spectrum P π W) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ h : H, W.mat (h:G) *ᵥ v = x (π h).toAdd • v := by
  have he : ∃ j, (spectral P π W x).col j ≠ 0 := by
    by_contra! hn
    apply (spectral_ne P π W x).mpr hx
    ext i j
    exact congrFun (hn j) i
  obtain ⟨j,hj⟩ := he
  refine ⟨spectral P π W x *ᵥ Pi.single j 1,by rwa [Matrix.mulVec_single_one],?_⟩
  intro h
  rw [Matrix.mulVec_mulVec,spectral_mul,Matrix.smul_mulVec]

theorem char_order_le {x : AddChar N ℂ} {R : ℕ}
    (h : ∀ n, IsOfFinOrder (x n) ∧ orderOf (x n) ≤ R) : addOrderOf x ≤ R := by
  obtain ⟨n,_,hn⟩ := univ.exists_max_image (fun n => orderOf (x n)) univ_nonempty
  have hp (t : N) := (h t).1.orderOf_pos
  refine le_trans (addOrderOf_le_of_nsmul_eq_zero (hp n) ?_) (h n).2
  apply AddChar.ext
  intro m
  rw [AddChar.nsmul_apply,AddChar.zero_apply,← orderOf_dvd_iff_pow_eq_one]
  have he := (Commute.all (x n) (x m)).orderOf_mul_pow_eq_lcm (hp n).ne' (hp m).ne'
  rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,← AddChar.map_add_eq_mul] at he
  have hl : Nat.lcm (orderOf (x n)) (orderOf (x m)) ≤ orderOf (x n) := by
    rw [← he]
    exact hn _ (mem_univ _)
  have hle := Nat.le_of_dvd (Nat.lcm_pos (hp n) (hp m)) (Nat.dvd_lcm_left _ _)
  exact (hl.antisymm hle) ▸ Nat.dvd_lcm_right _ _

theorem spectrum_order (hπ : Function.Surjective π) {R : ℕ}
    (hR : ∀ g : G, ∀ z : ℂ, ∀ v : ι → ℂ, v ≠ 0 → W.mat g *ᵥ v = z • v →
      IsOfFinOrder z ∧ orderOf z ≤ R)
    {x : AddChar N ℂ} (hx : x ∈ spectrum P π W) : addOrderOf x ≤ R := by
  obtain ⟨v,hv,he⟩ := spectral_eigen P π W hx
  apply char_order_le
  intro n
  obtain ⟨h,hh⟩ := hπ (Multiplicative.ofAdd n)
  have ht := he h
  rw [hh] at ht
  exact hR h _ v hv ht

theorem sum_spectral (hπ : Function.Surjective π) (hW : Factors π W) :
    ∑ x, spectral P π W x = 1 := by
  have hc : (Fintype.card N:ℂ) * Fintype.card π.ker = (Fintype.card H:ℂ) := by
    have hc := π.ker.index_mul_card
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hπ,Subgroup.card_top,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_multiplicative] at hc
    exact_mod_cast hc
  let f : H → Matrix ι ι ℂ :=
    fun h => (if (π h).toAdd = 0 then (Fintype.card N:ℂ) else 0) • W.mat (h:G)⁻¹
  have hf (h : H) (hn : h ∉ π.ker) : f h = 0 := by
    have hh : (π h).toAdd ≠ 0 := hn
    simp only [f,ite_eq_right hh,zero_smul]
  have hin (h : π.ker) : f h = (Fintype.card N:ℂ) • (1 : Matrix ι ι ℂ) := by
    have hh : (π h).toAdd = 0 := h.property
    unfold f
    rw [hh,ite_eq_left rfl,W.inv,hW h h.property,Matrix.conjTranspose_one]
  simp only [spectral_eq,← Finset.smul_sum]
  rw [sum_comm]
  simp only [← Finset.sum_smul,AddChar.sum_apply_eq_ite]
  change (1 / (Fintype.card H:ℂ)) • (∑ h, f h) = _
  rw [sum_supported π.ker f hf]
  simp only [hin,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  rw [mul_comm _ (Fintype.card N:ℂ)]
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  rw [hc]
  have hh : (Nat.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [one_div,inv_mul_cancel₀ hh,one_smul]


theorem sum_spectrum (hπ : Function.Surjective π) (hW : Factors π W) :
    ∑ x ∈ spectrum P π W, spectral P π W x = 1 := by
  refine Eq.trans (sum_subset (subset_univ _) fun x _ hx => ?_) (sum_spectral P π W hπ hW)
  exact by_contra fun hn => hx ((spectral_ne P π W x).mp hn)

theorem spectrum_nonempty [Nonempty ι] (hπ : Function.Surjective π) (hW : Factors π W) :
    (spectrum P π W).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hz
  have he := sum_spectrum P π W hπ hW
  rw [hz,sum_empty] at he
  exact zero_ne_one he

theorem scalar_of_spectrum (hπ : Function.Surjective π) (hW : Factors π W)
    (h : H) (z : ℂ) (hz : ∀ x ∈ spectrum P π W, x (π h).toAdd = z) :
    W.mat (h:G) = z • (1 : Matrix ι ι ℂ) := by
  have he : W.mat (h:G) * (∑ x ∈ spectrum P π W, spectral P π W x) =
      z • (∑ x ∈ spectrum P π W, spectral P π W x) := by
    rw [Matrix.mul_sum,Finset.smul_sum]
    exact sum_congr rfl fun x hx => by rw [spectral_mul,hz x hx]
  rw [sum_spectrum P π W hπ hW,Matrix.mul_one] at he
  exact he

theorem scalar_of_singleton (hπ : Function.Surjective π) (hW : Factors π W)
    {x : AddChar N ℂ} (hx : spectrum P π W = {x}) (h : H) :
    W.mat (h:G) = x (π h).toAdd • (1 : Matrix ι ι ℂ) := by
  apply scalar_of_spectrum P π W hπ hW
  intro y hy
  rw [hx,mem_singleton] at hy
  rw [hy]

def permAction {V Q : Type} [AddCommGroup V] [Group Q] (ρ : Q →* AddMonoid.End V) :
    Q →* Equiv.Perm V where
  toFun g := ⟨ρ g,ρ g⁻¹,Interaction.act_inv ρ g,Interaction.act_inv' ρ g⟩
  map_one' := Equiv.ext (Interaction.act_one ρ)
  map_mul' g h := Equiv.ext (Interaction.act_mul ρ g h)

@[simp] theorem permAction_apply {V Q : Type} [AddCommGroup V] [Group Q]
    (ρ : Q →* AddMonoid.End V) (g : Q) (v : V) : permAction ρ g v = ρ g v := rfl

variable {Q : Type} [Group Q] [H.Normal] (ρ : Q →* AddMonoid.End N) (q : G →* Q)
  (he : ∀ g h, (π (conjH H g h)).toAdd = ρ (q g) (π h).toAdd)

@[simp] theorem act_triv (g : G) : act P g P.triv = P.triv := by
  apply P.chi_injective
  funext h
  rw [chi_act,P.chi_triv,P.chi_triv]

include he in
theorem mem_spectrum_move (g : G) (x : AddChar N ℂ) :
    dualAction ρ (q g) x ∈ spectrum P π W ↔ x ∈ spectrum P π W := by
  rw [mem_spectrum,mem_spectrum,← mem_types_act P W g (twist P π x P.triv),
    act_twist_map P π ρ q he,act_triv]

include he in
theorem spectrum_transitive (hπ : Function.Surjective π) (hW : W.Scalar)
    {x y : AddChar N ℂ} (hx : x ∈ spectrum P π W) (hy : y ∈ spectrum P π W) :
    ∃ g : G, dualAction ρ (q g) x = y := by
  rw [mem_spectrum] at hx hy
  obtain ⟨g,hg⟩ := transitive_full P W hW hx hy
  rw [act_twist_map P π ρ q he,act_triv] at hg
  exact ⟨g,distinct_twists P π hπ hg⟩

def spectralSystem (hπ : Function.Surjective π) (hW : Factors π W) :
    System W ((permAction (dualAction ρ)).comp q) where
  p := spectral P π W
  adjoint x := projection_adjoint _ _ _
  idem x := projection_sq _ _ _
  orthogonal := fun h => projection_orthogonal _ _ (fun hx => h (distinct_twists P π hπ hx))
  total := sum_spectral P π W hπ hW
  move g x := by
    change W.mat g * projection P W (twist P π x P.triv) = _
    rw [projection_move,act_twist_map P π ρ q he,act_triv]
    rfl

include he in
@[simp] theorem spectralSystem_labels (hπ : Function.Surjective π) (hW : Factors π W) :
    (spectralSystem P π W ρ q he hπ hW).labels = spectrum P π W := by
  ext x
  rw [System.mem_labels]
  exact spectral_ne P π W x

end LogRank.Interaction.Clifford
