module

public import LogRank.Stretched.Sign.Queries
public import LogRank.Products

/-!
# Explicit bounds for abelian-product covers

The reduction allows any monotone cost function of the original rank.
After exchanging the indices of private factorizations, pull back to a
direct product. Its rank is at most the original rank raised to twice
the combined number of factors.
-/
@[expose] public section
noncomputable section
namespace LogRank
open scoped Classical

namespace Products

variable {G X Y : Type} [Group G] [Fintype G] {l m : ℕ} {P : GroupProperty} {cost : ℕ → ℝ}

def RankBudget (P : GroupProperty) (cost : ℕ → ℝ) : Prop :=
  ∀ (T : Type) [Group T] [Fintype T], P T → ∀ F : T → Bool,
    ∃ k : ℕ, Protocol (fun x y => F (x * y)) k ∧ (k : ℝ) ≤ cost (productMatrix F).rank

lemma budget_branch {d : ℕ} (hmono : Monotone cost) (closed : ProductClosed P)
    (h : RankBudget P cost) (f : G → Bool) (u v : G)
    (H : Fin l → Subgroup G) (K : Fin m → Subgroup G)
    (hH : ∀ i, P (H i)) (hK : ∀ i, P (K i)) (hlm : 2 * (l + m) ≤ d) :
    Protocol (fun x y => f (u * value H x * (v * value K y)))
      ⌊cost ((productMatrix f).rank ^ d)⌋₊ := by
  let T := (∀ i, H i) × (∀ j, K j)
  have hT : P T := closed.prod _ _
    (closed.pi _ (fun i => H i) hH) (closed.pi _ (fun j => K j) hK)
  let A (i : Fin l) : T →* G :=
    (H i).subtype.comp ((Pi.evalMonoidHom (fun i => H i) i).comp
      (MonoidHom.fst _ _))
  let B (j : Fin m) : T →* G :=
    (K j).subtype.comp ((Pi.evalMonoidHom (fun j => K j) j).comp
      (MonoidHom.snd _ _))
  obtain ⟨k,hp,hc⟩ := h T hT (pullback f u v A B)
  have hr := (rank_pullback f u v A B).trans (Nat.pow_le_pow_right (rank_pos f) hlm)
  have hp' := hp.mono (Nat.le_floor (hc.trans (hmono hr)))
  have hxy (x : ∀ i, H i) (y : ∀ j, K j) :
      (x, (1 : ∀ j, K j)) * ((1 : ∀ i, H i), y) = (x, y) := by
    simp
  have hF (x : ∀ i, H i) (y : ∀ j, K j) :
      pullback f u v A B (x, y) = f (u * value H x * (v * value K y)) := rfl
  simpa only [hxy, hF] using hp'.precomp (fun x => (x, 1)) (fun y => (1, y))

theorem budget_cover {t s : ℕ} {a : X → G} {b : Y → G}
    (hmono : Monotone cost) (hnn : ∀ r, 0 ≤ cost r)
    (closed : ProductClosed P) (h : RankBudget P cost)
    (ha : ProductCover P a l t) (hb : ProductCover P b m s) (f : G → Bool) :
    ∃ k : ℕ, Protocol (fun x y => f (a x * b y)) k ∧
      (k : ℝ) ≤ (Nat.clog 2 t : ℝ) + (Nat.clog 2 s : ℝ) +
        cost ((productMatrix f).rank ^ (2 * (l + m))) := by
  obtain ⟨u, p, H, hpl, hH, hxa⟩ := ha
  obtain ⟨v, q, K, hqm, hK, hyb⟩ := hb
  obtain ⟨idx, A, hA⟩ := factorize (H := H) hxa
  obtain ⟨idy, B, hB⟩ := factorize (H := K) hyb
  let L := cost ((productMatrix f).rank ^ (2*(l+m)))
  have hL : 0 ≤ L := hnn _
  refine ⟨⌊L⌋₊ + Nat.clog 2 s + Nat.clog 2 t, ?_, ?_⟩
  · have hbranch (i : Fin t) (j : Fin s) :=
      (budget_branch (d := 2*(l+m)) hmono closed h f (u i) (v j) (H i) (K j) (hH i) (hK j)
        (by specialize hpl i; specialize hqm j; omega)).precomp (A i) (B j)
    let F (i : Fin t) (j : Fin s) (x : X) (y : Y) :=
      f (u i * value (H i) (A i x) * (v j * value (K j) (B j y)))
    have hp' (i : Fin t) : Protocol (fun x y => F i (idy y) x y) (⌊L⌋₊ + Nat.clog 2 s) :=
      (Protocol.select idy (fun j y x => F i j x y) (fun j => (hbranch i j).flip)).flip
    simp_rw [hA, hB]
    exact Protocol.select idx (fun i x y => F i (idy y) x y) hp'
  · rw [Nat.cast_add, Nat.cast_add]
    change _ ≤ _ + L
    linarith [Nat.floor_le hL]

end Products

namespace Stretched.Sign
open Products

lemma abelian_budget (ha : AbelianStretched) :
    RankBudget Abelian (fun r => 2 * stretchedCost r) := by
  intro G inst _ hG f
  let : CommGroup G := { inst with mul_comm := hG }
  obtain ⟨k, _, _, hk, hcost⟩ := ha (Additive G) (fun x => f x.toMul)
  have hM : additionMatrix (fun x : Additive G => f x.toMul) =
      Matrix.reindex Additive.ofMul Additive.ofMul (productMatrix f) := rfl
  rw [hM, Matrix.rank_reindex] at hcost
  exact ⟨2 * k, hk.precomp Additive.ofMul Additive.ofMul, hcost⟩

theorem cover_on (ha : AbelianStretched) : AbelianCoverStretchedOn := by
  intro G X Y _ _ a b l m t s h₁ h₂ f
  have hmono : Monotone (fun r => 2 * stretchedCost r) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (stretchedCost_mono h) (by norm_num)
  exact budget_cover hmono (fun r => mul_nonneg (by norm_num) (stretchedCost_pos r).le)
    abelian_productClosed (abelian_budget ha) h₁ h₂ f

theorem cover (ha : AbelianStretched) : AbelianCoverStretched := by
  intro G _ _ l t ht f
  rw [two_mul,show 4*l = 2*(l+l) by omega]
  exact cover_on ha G G G id id l l t t ht ht f

end Stretched.Sign
end LogRank
