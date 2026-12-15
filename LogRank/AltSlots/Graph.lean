module

public import LogRank.AltSlots.Normalization

/-!
# The group of unitary implementers
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {N : Subgroup G} [N.Normal]
  (P : Table N A) (a : A)

/-- Elements of the inertia group admit determinant-one unitary implementers. -/
theorem exists_implementer (g : inertia (action P) a) :
    ∃ V : Matrix.unitaryGroup (Fin (P.dim a)) ℂ, V.val.det = 1 ∧ ∀ n : N,
      (P.rep a).mat (conjH N (g:G) n) * V.val = V.val * (P.rep a).mat n := by
  have he : (conjugated P (g:G)⁻¹ a).chi = (P.rep a).chi := by
    funext n
    change P.chi a (conjH N ((g:G)⁻¹)⁻¹ n) = P.chi a n
    rw [← chi_act,show act P (g:G)⁻¹ a = a from (g⁻¹).property]
  have h0 : (conjugated P (g:G)⁻¹ a).inter (P.rep a) ≠ ⊥ := by
    intro h
    have hc := URep.char_inner (conjugated P (g:G)⁻¹ a) (P.rep a)
    rw [he,P.orth,ite_eq_left rfl,h,finrank_bot,Nat.cast_zero,mul_zero] at hc
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hc
  obtain ⟨T,ht,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨V,hv,hd⟩ := normalized P a ht hne
  refine ⟨V,hd,fun n => ?_⟩
  have hi := (URep.mem_inter_iff _ _ _).mp hv n
  change (P.rep a).mat (conjH N ((g:G)⁻¹)⁻¹ n) * _ = _ at hi
  rwa [inv_inv] at hi

lemma le_inertia : N ≤ inertia (action P) a :=
  fun n hn => act_subgroup P ⟨n,hn⟩ a

/-- A group of pairs of conjugating elements and their implementing
unitaries. Allowing determinant of order dividing |N| ensures that all
the matrices of the original N-representation occur. -/
def graph : Subgroup (inertia (action P) a × Matrix.unitaryGroup (Fin (P.dim a)) ℂ) where
  carrier := {x | x.2.val.det ^ Fintype.card N = 1 ∧ ∀ n : N,
      (P.rep a).mat (conjH N (x.1:G) n) * x.2.val = x.2.val * (P.rep a).mat n}
  one_mem' := by
    refine ⟨?_,fun n => ?_⟩
    · change (1 : Matrix (Fin (P.dim a)) _ ℂ).det ^ _ = 1
      rw [Matrix.det_one,one_pow]
    · change (P.rep a).mat (conjH N 1 n) * 1 = 1 * (P.rep a).mat n
      rw [map_one,MulAut.one_apply,Matrix.mul_one,Matrix.one_mul]
  mul_mem' := by
    rintro x y ⟨hx,hi⟩ ⟨hy,hj⟩
    refine ⟨?_,fun n => ?_⟩
    · change (x.2.val * y.2.val).det ^ _ = 1
      rw [Matrix.det_mul,mul_pow,hx,hy,one_mul]
    · change (P.rep a).mat (conjH N ((x.1:G) * y.1) n) * (x.2.val * y.2.val) =
        x.2.val * y.2.val * (P.rep a).mat n
      rw [map_mul,MulAut.mul_apply,← Matrix.mul_assoc,hi,
        Matrix.mul_assoc,hj,Matrix.mul_assoc]
  inv_mem' := by
    rintro x ⟨hx,hi⟩
    have hi₁ : x.2.val * (x.2⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel x.2)
    have hi₂ : (x.2⁻¹).val * x.2.val = 1 := congrArg Subtype.val (inv_mul_cancel x.2)
    refine ⟨?_,fun n => ?_⟩
    · have hd := congrArg (fun M => Matrix.det M ^ Fintype.card N) hi₁
      rw [Matrix.det_mul,mul_pow,hx,one_mul,Matrix.det_one,one_pow] at hd
      exact hd
    · change (P.rep a).mat (conjH N (x.1:G)⁻¹ n) * (x.2⁻¹).val =
        (x.2⁻¹).val * (P.rep a).mat n
      have hh := hi (conjH N (x.1:G)⁻¹ n)
      rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at hh
      rw [← Matrix.one_mul ((P.rep a).mat (conjH N (x.1:G)⁻¹ n)),← hi₂,
        Matrix.mul_assoc _ x.2.val _,← hh,Matrix.mul_assoc,Matrix.mul_assoc,hi₁,Matrix.mul_one]

def projection₁ : graph P a →* inertia (action P) a :=
  (MonoidHom.fst _ _).comp (graph P a).subtype

def projection₂ : graph P a →* Matrix.unitaryGroup (Fin (P.dim a)) ℂ :=
  (MonoidHom.snd _ _).comp (graph P a).subtype

lemma projection₁_surjective : Function.Surjective (projection₁ P a) := by
  intro g
  obtain ⟨V,hd,hv⟩ := exists_implementer P a g
  exact ⟨⟨(g,V),by exact ⟨by rw [hd,one_pow],hv⟩⟩,rfl⟩

lemma projection₂_inter (x : graph P a) (n : N) :
    (P.rep a).mat (conjH N (projection₁ P a x:G) n) * (projection₂ P a x).val =
      (projection₂ P a x).val * (P.rep a).mat n := x.property.2 n

lemma projection₂_det (x : graph P a) :
    (projection₂ P a x).val.det ^ Fintype.card N = 1 := x.property.1

lemma contains_rep (n : N) :
    ∃ x : graph P a, (projection₁ P a x:G) = n ∧ (projection₂ P a x).val = (P.rep a).mat n := by
  have hu : (P.rep a).mat n ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,← (P.rep a).inv,
      ← map_mul,mul_inv_cancel,map_one]
  refine ⟨⟨(⟨n,le_inertia P a n.property⟩,⟨(P.rep a).mat n,hu⟩),?_⟩,rfl,rfl⟩
  refine ⟨?_,fun k => ?_⟩
  · change ((P.rep a).mat n).det ^ Fintype.card N = 1
    rw [← Matrix.det_pow,← map_pow,pow_card_eq_one,map_one,Matrix.det_one]
  · change (P.rep a).mat (n*k*n⁻¹) * (P.rep a).mat n = (P.rep a).mat n * (P.rep a).mat k
    rw [← map_mul,inv_mul_cancel_right,map_mul]

lemma scalar_ker (x : (projection₁ P a).ker) :
    ∃ z : ↥(Polynomial.nthRootsFinset (P.dim a * Fintype.card N) (1:ℂ)),
      (projection₂ P a x).val = z.val • 1 := by
  have hh : projection₁ P a x = 1 := x.property
  have hm : ∀ n : N, (P.rep a).mat n * (projection₂ P a x).val =
      (projection₂ P a x).val * (P.rep a).mat n := by
    intro n
    have hi := projection₂_inter P a x n
    rw [hh,Subgroup.coe_one,map_one,MulAut.one_apply] at hi
    exact hi
  obtain ⟨z,hz⟩ := P.schur a _ hm
  refine ⟨⟨z,?_⟩,hz⟩
  rw [Polynomial.mem_nthRootsFinset (Nat.mul_pos (P.pos a) Fintype.card_pos),pow_mul]
  have hd := projection₂_det P a x
  rwa [hz,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at hd

instance graph_finite : Finite (graph P a) := by
  refine (projection₁ P a).finite_iff_finite_ker_range.mpr ⟨?_,inferInstance⟩
  choose f hf using scalar_ker P a
  refine Finite.of_injective f fun x y he => ?_
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact (MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm
  · exact Subtype.ext ((hf x).trans (by rw [he,← hf]; rfl))

end LogRank.AltSlots
