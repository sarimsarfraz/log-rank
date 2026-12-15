module

public import LogRank.Interaction.Clifford.System
public import LogRank.Interaction.Clifford.Action

/-!
# Clifford theory for equivariant systems

Averaging a projection by conjugation gives the order of its stabilizer
times the identity. This proves transitivity and the degree formula.
Applying the same averaging argument to a commuting endomorphism of
one piece proves irreducibility on the stabilizer.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G B ι : Type} [Group G] [Fintype G] [Fintype B]
  [Fintype ι] [DecidableEq ι]

theorem sum_supported {M : Type} [AddCommMonoid M] (L : Subgroup G)
    (f : G → M) (h : ∀ g ∉ L, f g = 0) : ∑ g, f g = ∑ g : L, f (g:G) := by
  rw [← Finset.sum_subtype (univ.filter (· ∈ L)) (fun x => by simp) f]
  exact (sum_subset (subset_univ _) fun g _ hg => h g (by simpa using hg)).symm

theorem scalar_average (U : URep G ι) (hU : U.Scalar) (M : Matrix ι ι ℂ) :
    ∃ z : ℂ, (∑ g : G, U.mat g * M * U.mat g⁻¹) = z • (1 : Matrix ι ι ℂ) := by
  apply hU
  rw [URep.mem_inter_iff]
  intro k
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_
  change _ = U.mat (k*g) * M * U.mat (k*g)⁻¹ * U.mat k
  rw [Matrix.mul_assoc _ (U.mat (k*g)⁻¹),← map_mul,mul_inv_rev,inv_mul_cancel_right,map_mul]
  simp only [Matrix.mul_assoc]

namespace System
variable {U : URep G ι} {β : G →* Equiv.Perm B} (S : System U β)

theorem average (hU : U.Scalar) {b : B} (hb : b ∈ S.labels) :
    ∑ g, S.p (β g b) = (Fintype.card (inertia β b):ℂ) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨z,hz⟩ := scalar_average U hU (S.p b)
  simp only [S.conjugate] at hz
  have he := congrArg (· * S.p b) hz
  rw [Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,
    sum_supported (inertia β b) _ (fun _ hg => S.orthogonal hg)] at he
  have h (g : inertia β b) : β (g:G) b = b := g.property
  simp only [h,S.idem,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ] at he
  have hh := smul_left_injective ℂ ((S.mem_labels b).mp hb) he
  exact hz.trans (by rw [hh])

theorem transitive (hU : U.Scalar) {a b : B} (ha : a ∈ S.labels) (hb : b ∈ S.labels) :
    ∃ g : G, β g a = b := by
  by_contra! he
  have hh := congrArg (· * S.p b) (S.average hU ha)
  rw [Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,sum_eq_zero (fun g _ => S.orthogonal (he g))] at hh
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ((S.mem_labels b).mp hb)) hh.symm

theorem degree (hU : U.Scalar) {b : B} (hb : b ∈ S.labels) :
    (inertia β b).index * S.dim b = Fintype.card ι := by
  have he := congrArg Matrix.trace (S.average hU hb)
  rw [Matrix.trace_sum,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at he
  simp only [S.trace,S.dim_move,sum_const,card_univ,nsmul_eq_mul] at he
  have hn : Fintype.card G * S.dim b = Fintype.card (inertia β b) * Fintype.card ι := by
    exact_mod_cast he
  have hi := (inertia β b).index_mul_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hi
  rw [← hi,mul_comm (inertia β b).index,mul_assoc] at hn
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hn

theorem index (hU : U.Scalar) {b : B} (hb : b ∈ S.labels) :
    (inertia β b).index = S.labels.card := by
  apply Nat.eq_of_mul_eq_mul_right (S.dim_pos hb)
  rw [S.degree hU hb,← S.sum_dim]
  have he (a : B) (ha : a ∈ S.labels) : S.dim a = S.dim b := by
    obtain ⟨g,rfl⟩ := S.transitive hU hb ha
    exact S.dim_move _ _
  rw [sum_congr rfl he,sum_const,smul_eq_mul]


theorem block_irreducible (hU : U.Scalar) (b : B) : (S.block b).Scalar := by
  intro M hM
  rw [URep.mem_inter_iff] at hM
  let J : Matrix ι (Fin (S.dim b)) ℂ := (S.basis b).J
  let T := J * M * Jᴴ
  have hj : S.p b * J = J := (S.basis b).mul_embedding
  have ht : S.p b * T = T := by
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hj]
  have inter (g : inertia β b) : U.mat (g:G) * T = T * U.mat (g:G) := by
    have h₁ : U.mat (g:G) * J = J * (S.block b).mat g :=
      (S.basis b).embedding_inter U _ (S.fixed b) g
    have h₂ : Jᴴ * U.mat (g:G) = (S.block b).mat g * Jᴴ :=
      (S.basis b).adjoint_inter U _ (S.fixed b) g
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁,Matrix.mul_assoc J,hM g]
    simp only [Matrix.mul_assoc,h₂]
  have outside (g : G) (hg : g ∉ inertia β b) :
      S.p b * (U.mat g * T * U.mat g⁻¹) = 0 := by
    have ho : S.p b * (U.mat g * S.p b) = 0 := by
      rw [S.move,← Matrix.mul_assoc,S.orthogonal (Ne.symm hg),Matrix.zero_mul]
    rw [← ht,← Matrix.mul_assoc (U.mat g),← Matrix.mul_assoc,← Matrix.mul_assoc,ho,
      Matrix.zero_mul,Matrix.zero_mul]
  obtain ⟨z,hz⟩ := scalar_average U hU T
  have he := congrArg (S.p b * ·) hz
  rw [Matrix.mul_sum,sum_supported (inertia β b) _ outside,Matrix.mul_smul,Matrix.mul_one] at he
  have hin (g : inertia β b) : S.p b * (U.mat (g:G) * T * U.mat (g:G)⁻¹) = T := by
    rw [inter,Matrix.mul_assoc T,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one,ht]
  simp only [hin,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ] at he
  let n := (Fintype.card (inertia β b):ℂ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hl := congrArg (fun R => Jᴴ * R * J) he
  have hs : Jᴴ * J = 1 := (S.basis b).orth
  have hm : Jᴴ * T * J = M := by
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hs,Matrix.one_mul,Matrix.mul_assoc,hs,
      Matrix.mul_one]
  simp only [Matrix.mul_smul,Matrix.smul_mul,hm,Matrix.mul_assoc Jᴴ (S.p b),hj,hs] at hl
  refine ⟨n⁻¹ * z,?_⟩
  change n • M = z • (1 : Matrix _ _ ℂ) at hl
  rw [← smul_smul,← hl,inv_smul_smul₀ hn]

end System

variable {A : Type} [Fintype A] {H : Subgroup G} [H.Normal]

def isotypic (P : Table H A) (U : URep G ι) : System U (action P) where
  p := projection P U
  adjoint := projection_adjoint P U
  idem := projection_sq P U
  orthogonal := projection_orthogonal P U
  total := sum_projection P U
  move := projection_move P U

@[simp] theorem isotypic_labels (P : Table H A) (U : URep G ι) :
    (isotypic P U).labels = types P U := by
  ext a
  rw [System.mem_labels]
  exact projection_ne_iff P U a

theorem isotypic_dim (P : Table H A) (U : URep G ι) (a : A) :
    (isotypic P U).dim a = P.dim a * P.multiplicity (U.restrict H) a := by
  apply Nat.cast_injective (R := ℂ)
  rw [← System.trace,Nat.cast_mul]
  exact projection_trace P U a

end LogRank.Interaction.Clifford
