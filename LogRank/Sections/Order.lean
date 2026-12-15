module
public import LogRank.Sections.Component

/-! Order bounds for commuting products and their centers. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {L K A N : Subgroup G} {s : Finset (Subgroup G)}

def productHom (hc : L ≤ centralizer K) : L × K →* G where
  toFun x := (x.1 : G) * (x.2 : G)
  map_one' := one_mul 1
  map_mul' x y := by
    have hh := mem_centralizer_iff.mp (hc y.1.property) x.2 x.2.property
    change ((x.1 : G)*y.1) * ((x.2:G)*y.2) = (x.1*x.2:G)*(y.1*y.2:G)
    rw [mul_assoc,← mul_assoc (y.1:G),← hh,mul_assoc,mul_assoc]

lemma product_range (hc : L ≤ centralizer K) :
    (productHom hc).range = L ⊔ K := by
  apply le_antisymm
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (L ⊔ K).mul_mem ((show L ≤ L ⊔ K from le_sup_left) x.2)
      ((show K ≤ L ⊔ K from le_sup_right) y.2)
  refine sup_le (fun x hx => ⟨(⟨x,hx⟩,1),?_⟩) (fun y hy => ⟨(1,⟨y,hy⟩),?_⟩)
  · exact mul_one x
  exact one_mul y

lemma mem_sup (hc : L ≤ centralizer K) {x : G} (h : x ∈ L ⊔ K) :
    ∃ y ∈ L, ∃ z ∈ K, y*z = x := by
  rw [← product_range hc] at h
  obtain ⟨⟨u,v⟩,rfl⟩ := h
  exact ⟨_,u.2,_,v.2,rfl⟩

variable [Finite G]

lemma log_nat_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : log (a:ℝ) ≤ log (b:ℝ) :=
  log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

lemma log_sup (hc : L ≤ centralizer K) :
    log (Nat.card (L ⊔ K : Subgroup G):ℝ) ≤ log (Nat.card L:ℝ) + log (Nat.card K:ℝ) := by
  have h := Nat.card_le_card_of_surjective (productHom hc).rangeRestrict
    (productHom hc).rangeRestrict_surjective
  rw [product_range hc,Nat.card_prod] at h
  refine (log_nat_mono Nat.card_pos h).trans_eq ?_
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

lemma Commutes.order (hc : Commutes s) (h : ∀ L ∈ s, log (Nat.card L:ℝ) ≤ B) :
    log (Nat.card (Joined s):ℝ) ≤ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp [Joined]
  | @insert L t ht ih =>
    have hsub := subset_insert L t
    have hh := hc.outside hsub (mem_insert_self _ _) ht
    rw [show Joined (insert L t) = L ⊔ Joined t by simp [Joined],card_insert_of_notMem ht,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (log_sup (le_centralizer_iff.mp hh)).trans (add_le_add (h _ (mem_insert_self _ _))
      (ih (hc.subset hsub) (fun K hK => h K (hsub hK))))

lemma log_order (N : Subgroup G) :
    log (Nat.card G:ℝ) = log (Nat.card N:ℝ) + log (N.index:ℝ) := by
  rw [← N.card_mul_index,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr index_pos.ne')]

lemma Component.size (h : Component L) (hs : Small G B)
    {D : ℝ} (hz : log (Nat.card (center L):ℝ) ≤ D) : log (Nat.card L:ℝ) ≤ D + B := by
  rw [log_order (center L)]
  exact add_le_add hz (h.factor_size hs)

lemma Layer.zone (hn : Layer N) (ha : Atom N L) :
    (center L).map L.subtype ≤ N ⊓ centralizer N := by
  refine le_inf ((map_subtype_le _).trans ha.le) (le_centralizer_iff.mpr ?_)
  rw [← ha.join hn]
  refine joined_le fun K hk => ?_
  by_cases he : K = L
  · subst K
    refine le_centralizer_iff.mp ?_
    rintro _ ⟨x,hx,rfl⟩
    exact mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp hx (⟨y,hy⟩ : L))
  exact (ha.commutes hn K hk L (orbit_self L) he).trans (centralizer_le (map_subtype_le _))

lemma Layer.center_bound (hn : Layer N) (ha : Atom N L) :
    Nat.card (center L) ≤ Nat.card (N ⊓ centralizer N : Subgroup G) := by
  have hi := Nat.card_le_card_of_injective _ (L.subtype.subgroupMap_injective (center L)
    L.subtype_injective)
  exact hi.trans (card_le_of_le (hn.zone ha))

end LogRank.Sections
