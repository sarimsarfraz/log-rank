module
public import LogRank.Interaction.Solvable.ClassTwo
public import LogRank.Nilpotent.Generators

/-!
# Order bound for faithful solvable matrix groups

The normal core of class at most two controls the entire group by
conjugation. Count possible images of a short generating set of the
core. Neither irreducibility nor an eigenvalue order bound is needed.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Subgroup Real
open scoped Classical commutatorElement

variable {G ι : Type} [Group G] [Finite G]

lemma generators (h : ClassTwo G) :
    ∃ X : Finset G, 2 ^ X.card ≤ Nat.card G ∧ closure (X : Set G) = ⊤ := by
  have hn : upperCentralSeries G 2 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => mem_upperCentralSeries_succ_iff.mpr fun y => ?_
    rw [upperCentralSeries_one]
    exact h x y
  obtain ⟨X, hx, he⟩ := Nilpotent.generators hn ⊥
  rw [index_bot] at hx
  refine ⟨X, hx, eq_top_iff.mpr fun g _ => ?_⟩
  obtain ⟨t, ht, j, hj, hg⟩ := he g
  rw [mem_bot.mp hj, mul_one] at hg
  exact hg ▸ ht

omit [Finite G] in
lemma aut_eq {X : Finset G} (hx : closure (X : Set G) = ⊤) {f g : MulAut G}
    (hf : ∀ x ∈ X, f x = g x) : f = g := by
  ext x
  have h : x ∈ closure (X : Set G) := hx.symm ▸ mem_top _
  refine closure_induction (p := fun z _ => f z = g z) hf (by simp) ?_ ?_ h
  · intro u v _ _ hu hv
    rw [map_mul, map_mul, hu, hv]
  intro u _ hu
  rw [map_inv, map_inv, hu]

lemma automorphism_bound (C : Subgroup G) [C.Normal] (hc : ClassTwo C) :
    log ((MulAut.conjNormal (H := C)).ker.index : ℝ) ≤ 2 * log (Nat.card C : ℝ)^2 := by
  let f : G →* MulAut C := MulAut.conjNormal
  obtain ⟨X,hx,hgen⟩ := generators hc
  let ev (u : f.range) (x : X) := u.val x.val
  have hi : Function.Injective ev := by
    intro u v h
    exact Subtype.ext (aut_eq hgen fun x hx => congrFun h ⟨x,hx⟩)
  have hi' : f.ker.index ≤ Nat.card C ^ X.card := by
    rw [index_ker]
    have hb := Nat.card_le_card_of_injective ev hi
    simpa only [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe] using hb
  have hk : (X.card : ℝ) ≤ 2 * log (Nat.card C : ℝ) := by
    have hh := log_mono_nat (by positivity) hx
    rw [Nat.cast_pow, Nat.cast_two, log_pow] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg X.card)]
  refine (log_mono_nat index_pos hi').trans ?_
  rw [Nat.cast_pow, log_pow]
  exact (mul_le_mul_of_nonneg_right hk (log_natCast_nonneg _)).trans_eq (by ring)

lemma conjugation_bound (C : Subgroup G) [C.Normal] (hc : ClassTwo C)
    (h : centralizer C ≤ C) :
    log (Nat.card G : ℝ) ≤ log (Nat.card C : ℝ) + 2 * log (Nat.card C : ℝ)^2 := by
  let f : G →* MulAut C := MulAut.conjNormal
  have hk : f.ker ≤ C := by
    intro g hg
    refine h (mem_centralizer_iff.mpr fun x hx => ?_)
    have hh := congrArg (fun t : MulAut C => (t ⟨x,hx⟩ : G)) (MonoidHom.mem_ker.mp hg)
    change (MulAut.conjNormal g (⟨x,hx⟩ : C) : G) = x at hh
    rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at hh
    exact hh.symm
  rw [← f.ker.card_mul_index, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr index_pos.ne')]
  exact add_le_add (log_mono_nat Nat.card_pos (card_le_of_le hk)) (automorphism_bound C hc)

lemma center_order (C : Subgroup G) [C.Normal] {B : ℝ}
    (hB : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → log (Nat.card H : ℝ) ≤ B) :
    log (Nat.card (center C) : ℝ) ≤ B := by
  let Z := C ⊓ centralizer C
  have hm : IsMulCommutative Z :=
    le_centralizer_iff_isMulCommutative.mp
      ((show Z ≤ centralizer C from inf_le_right).trans (centralizer_le
        (show (Z : Set G) ⊆ C from inf_le_left)))
  let j (z : center C) : Z := ⟨z.val.val, z.val.property, mem_centralizer_iff.mpr fun x hx =>
    congrArg Subtype.val (mem_center_iff.mp z.property (⟨x,hx⟩ : C))⟩
  have hi : Function.Injective j :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : Z => z.val) he))
  exact (log_mono_nat Nat.card_pos (Nat.card_le_card_of_injective j hi)).trans
    (hB Z inferInstance hm)

def orderCost (B : ℝ) (d : ℕ) : ℝ :=
  let T := B * (1 + 4 * log (d:ℝ))
  T + 2 * T^2

/-- Order of a faithful finite solvable unitary group, given an order
bound on its abelian normal subgroups. The logarithm is natural. -/
theorem order_bound [Group.IsSolvable G] [Fintype ι] [DecidableEq ι] (U : URep G ι)
    (hu : Function.Injective U.mat) {B : ℝ}
    (hB : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → log (Nat.card H : ℝ) ≤ B) :
    log (Nat.card G : ℝ) ≤ orderCost B (Fintype.card ι) := by
  obtain ⟨C, hC, hc, hh⟩ := exists_core G
  let : C.Normal := hC
  have hi : Function.Injective (U.restrict C).mat :=
    fun _ _ he => Subtype.ext (hu he)
  have ht := (class_two_order _ hi hc).trans (mul_le_mul_of_nonneg_right (center_order C hB)
    (by linarith only [log_natCast_nonneg (Fintype.card ι)]))
  refine (conjugation_bound C hc hh).trans ?_
  exact add_le_add ht (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) ht _) (by norm_num))

end LogRank.Interaction.Solvable
