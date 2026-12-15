module
public import LogRank.Sections.Core
public import LogRank.Interaction.Solvable.Order

/-! Size of a finite matrix group in terms of the number of components. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy
variable {P C N L : Subgroup G} {s : Finset (Subgroup G)} {D m : ℝ}

/-- Bound for the abelian normal subgroups of G. -/
def AbelianBound (G : Type) [Group G] (D : ℝ) : Prop :=
  ∀ N : Subgroup G, N.Normal → IsMulCommutative N → log (Nat.card N:ℝ) ≤ D

lemma Core.center_in_product (h : Core C s) (hl : L ∈ s) :
    (center L).map L.subtype ≤ (C ⊔ Joined s) ⊓ centralizer (C ⊔ Joined s : Subgroup G) := by
  have ht := (map_subtype_le (center L)).trans (le_joined hl)
  refine le_inf (ht.trans le_sup_right) (central_sup (ht.trans h.central) (le_centralizer_iff.mpr ?_))
  refine joined_le fun K hk => ?_
  by_cases he : K = L
  · subst K
    refine le_centralizer_iff.mp ?_
    rintro _ ⟨x,hx,rfl⟩
    exact mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp hx (⟨y,hy⟩ : L))
  exact (h.commute K hk L hl he).trans (centralizer_le (map_subtype_le _))

lemma abelian_center (P : Subgroup G) : IsMulCommutative (P ⊓ centralizer P : Subgroup G) :=
  le_centralizer_iff_isMulCommutative.mp
    ((show P ⊓ centralizer P ≤ centralizer P from inf_le_right).trans
      (centralizer_le (show P ⊓ centralizer P ≤ P from inf_le_left)))

variable [Finite G]

lemma Core.bound (h : Core C s) (hs : Small G B) (hD : AbelianBound G D)
    (hl : L ∈ s) : log (Nat.card L:ℝ) ≤ D + B := by
  let _ := h.product_normal
  refine (h.components L hl).size hs ?_
  have hi := Nat.card_le_card_of_injective _ (L.subtype.subgroupMap_injective (center L)
    L.subtype_injective)
  exact (log_nat_mono Nat.card_pos (hi.trans (card_le_of_le (h.center_in_product hl)))).trans
    (hD _ inferInstance (abelian_center _))

lemma log_conj (P : Subgroup G) [P.Normal] (h : centralizer P ≤ P) :
    log (Nat.card G:ℝ) ≤ log (Nat.card P:ℝ) + 2 * log (Nat.card P:ℝ)^2 := by
  rw [log_order (centralizer (P : Set G))]
  exact add_le_add (log_nat_mono Nat.card_pos (card_le_of_le h)) (centralizer_bound_normal _)

def cost (D B m : ℝ) (d : ℕ) : ℝ :=
  let T := D * (1 + 4 * log (d:ℝ)) + m * (D+B)
  T + 2 * T^2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Core.order (h : Core C s) (hc : centralizer (C ⊔ Joined s : Subgroup G) ≤ C ⊔ Joined s)
    (hs : Small G B) (hD : AbelianBound G D) (hdb : 0 ≤ D+B) (hm : (s.card:ℝ) ≤ m)
    (U : URep G ι) (hu : Function.Injective U.mat) :
    log (Nat.card G:ℝ) ≤ cost D B m (Fintype.card ι) := by
  let _ := h.normal
  let _ := h.product_normal
  have hi : Function.Injective (U.restrict C).mat := fun _ _ he => Subtype.ext (hu he)
  have hC := (Interaction.Solvable.class_two_order _ hi
    (Interaction.Solvable.class_two_of_comm h.classTwo)).trans
    (mul_le_mul_of_nonneg_right (Interaction.Solvable.center_order C hD)
      (by linarith only [log_natCast_nonneg (Fintype.card ι)]))
  have hE := (h.commute.order (fun _ hl => h.bound hs hD hl)).trans
    (mul_le_mul_of_nonneg_right hm hdb)
  have ht := (log_sup (le_centralizer_iff.mp h.central)).trans (add_le_add hC hE)
  exact (log_conj _ hc).trans (add_le_add ht (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) ht _) (by norm_num)))

end LogRank.Sections
