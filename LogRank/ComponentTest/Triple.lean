module

public import LogRank.ComponentTest.Fix

/-!
# From endomorphisms to arbitrary intertwiners by triple products
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

variable {N : Subgroup G} {X Y Z : Matrix ι κ ℂ}

lemma inter_mul {τ : Type} [Fintype τ] [DecidableEq τ] {W : URep G τ}
    {Z : Matrix κ τ ℂ} (hX : X ∈ U.inter V) (hZ : Z ∈ V.inter W) :
    X * Z ∈ U.inter W := by
  rw [URep.mem_inter_iff] at hX hZ ⊢
  intro g
  rw [← Matrix.mul_assoc,hX,Matrix.mul_assoc,hZ,Matrix.mul_assoc]

lemma move_left (hv : (V.restrict K).inter (V.restrict K) ≤ (V.restrict N).inter (V.restrict N))
    {g : G} (hg : g ∈ N) (X : Matrix ι κ ℂ)
    (hY : Y ∈ (U.restrict K).inter (V.restrict K)) (hZ : Z ∈ (U.restrict K).inter (V.restrict K)) :
    U.act V g (X * Yᴴ * Z) = U.act V g X * Yᴴ * Z := by
  have hm := hv (inter_mul (URep.inter_adjoint hY) hZ)
  have he : V.mat g⁻¹ * (Yᴴ * Z) = (Yᴴ * Z) * V.mat g⁻¹ :=
    (URep.mem_inter_iff _ _ _).mp hm ⟨_,N.inv_mem hg⟩
  simp only [URep.act_apply,Matrix.mul_assoc]
  rw [he,Matrix.mul_assoc]

lemma move_right (hu : (U.restrict K).inter (U.restrict K) ≤ (U.restrict N).inter (U.restrict N))
    {g : G} (hg : g ∈ N) (hX : X ∈ (U.restrict K).inter (V.restrict K))
    (hY : Y ∈ (U.restrict K).inter (V.restrict K)) (Z : Matrix ι κ ℂ) :
    U.act V g (X * Yᴴ * Z) = X * Yᴴ * U.act V g Z := by
  have hm := hu (inter_mul hX (URep.inter_adjoint hY))
  have he : U.mat g * (X * Yᴴ) = (X * Yᴴ) * U.mat g :=
    (URep.mem_inter_iff _ _ _).mp hm ⟨_,hg⟩
  rw [URep.act_apply,URep.act_apply,← Matrix.mul_assoc (U.mat g),he]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
open scoped ComplexOrder in
lemma triple_zero (h : X * Xᴴ * X = 0) : X = 0 := by
  have he : (Xᴴ * X)ᴴ * (Xᴴ * X) = 0 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc X,h,Matrix.mul_zero]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp he)

/-- Actions on the intertwiner space respecting both endomorphism algebras commute.
For a triple product, move one action to the left factor and the other to the right. -/
lemma cross_commute [K.Normal]
    (hu : (U.restrict K).inter (U.restrict K) ≤ (U.restrict N).inter (U.restrict N))
    (hv : (V.restrict K).inter (V.restrict K) ≤ (V.restrict N).inter (V.restrict N))
    (hX : X ∈ (U.restrict K).inter (V.restrict K))
    (g : G) (hg : g ∈ N) (k : G) (hk : k ∈ N) :
    U.act V g (U.act V k X) = U.act V k (U.act V g X) := by
  let Y := U.act V g (U.act V k X) - U.act V k (U.act V g X)
  have hY : Y ∈ (U.restrict K).inter (V.restrict K) :=
    Submodule.sub_mem _ (act_inter (act_inter hX k) g) (act_inter (act_inter hX g) k)
  apply sub_eq_zero.mp
  apply triple_zero
  change (U.act V g (U.act V k X) - U.act V k (U.act V g X)) * Yᴴ * Y = 0
  rw [Matrix.sub_mul,Matrix.sub_mul,sub_eq_zero]
  rw [← move_left hv hg _ hY hY,← move_left hv hk _ hY hY,
    ← move_left hv hk _ hY hY,← move_left hv hg _ hY hY]
  rw [move_right hu hk hX hY,move_left hv hg _ hY (act_inter hY k),
    move_left hv hg _ hY hY,move_right hu hk (act_inter hX g) hY]

theorem transfer_of_endo (hφ : Function.Surjective φ) (hp : ⁅L,L⁆ = L)
    (hu : (U.restrict φ.ker).inter (U.restrict φ.ker) ≤
      (U.restrict (L.comap φ)).inter (U.restrict (L.comap φ)))
    (hv : (V.restrict φ.ker).inter (V.restrict φ.ker) ≤
      (V.restrict (L.comap φ)).inter (V.restrict (L.comap φ))) :
    (U.restrict φ.ker).inter (V.restrict φ.ker) ≤
      (U.restrict (L.comap φ)).inter (V.restrict (L.comap φ)) :=
  fun _ hX => perfect_fixed hφ hp hX (cross_commute hu hv hX)

end LogRank.ComponentTest
