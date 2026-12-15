module

public import LogRank.Products.Protocol

/-!
# Covering by products of abelian subgroups

The reduction applies to any class of finite groups closed under direct
products once the subpower bound holds on the class. In particular it
turns the abelian theorem into a theorem about nonabelian groups.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

open Products

theorem group_cover_subpower_on {P : GroupProperty} (closed : ProductClosed P)
    (hp : GroupSubpower P) : GroupCoverSubpowerOn P := by
  intro l m ε hε
  let d := 2 * (l + m) + 1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨C, hC, h⟩ := hp (ε / d) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro G X Y _ _ a b t s ha hb f
  obtain ⟨u, p, H, hpl, hH, hxa⟩ := ha
  obtain ⟨v, q, K, hqm, hK, hyb⟩ := hb
  obtain ⟨idx, A, hA⟩ := factorize (H := H) hxa
  obtain ⟨idy, B, hB⟩ := factorize (H := K) hyb
  let L := C * ((productMatrix f).rank : ℝ) ^ ε
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⌊L⌋₊ + Nat.clog 2 s + Nat.clog 2 t, ?_, ?_⟩
  · have hbranch (i : Fin t) (j : Fin s) :=
      (branch hε hC hd closed h f (u i) (v j) (H i) (K j) (hH i) (hK j)
        (by specialize hpl i; specialize hqm j; unfold d; omega)).precomp (A i) (B j)
    let F (i : Fin t) (j : Fin s) (x : X) (y : Y) :=
      f (u i * value (H i) (A i x) * (v j * value (K j) (B j y)))
    have hp' (i : Fin t) : Protocol (fun x y => F i (idy y) x y) (⌊L⌋₊ + Nat.clog 2 s) :=
      (Protocol.select idy (fun j y x => F i j x y) (fun j => (hbranch i j).flip)).flip
    simp_rw [hA, hB]
    exact Protocol.select idx (fun i x y => F i (idy y) x y) hp'
  · rw [Nat.cast_add, Nat.cast_add]
    change _ ≤ _ + L
    linarith [Nat.floor_le hL]

theorem group_cover_subpower {P : GroupProperty} (closed : ProductClosed P)
    (hp : GroupSubpower P) : GroupCoverSubpower P := by
  intro l ε hε
  obtain ⟨C, hC, h⟩ := group_cover_subpower_on closed hp l l ε hε
  refine ⟨C, hC, ?_⟩
  intro G _ _ t ht f
  rw [two_mul]
  exact h G G G id id t t ht ht f

lemma abelian_productClosed : ProductClosed Abelian where
  pi _ _ _ _ h x y := funext fun i => h i (x i) (y i)
  prod _ _ _ _ _ _ h k x y := Prod.ext (h x.1 y.1) (k x.2 y.2)

lemma abelian_group_subpower (ha : AbelianSubpower) : GroupSubpower Abelian := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := ha ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro G inst _ hG f
  let : CommGroup G := { inst with mul_comm := hG }
  obtain ⟨k, _, _, hk, hcost⟩ := h (Additive G) (fun x => f x.toMul)
  have hM : additionMatrix (fun x : Additive G => f x.toMul) =
      Matrix.reindex Additive.ofMul Additive.ofMul (productMatrix f) := rfl
  rw [hM, Matrix.rank_reindex] at hcost
  exact ⟨2 * k, hk.precomp Additive.ofMul Additive.ofMul, hcost⟩

/-- Covering by t translates of products of at most l abelian subgroups
adds exactly two ceiling-logarithmic index budgets. -/
theorem abelian_cover_subpower (ha : AbelianSubpower) : AbelianCoverSubpower :=
  group_cover_subpower abelian_productClosed (abelian_group_subpower ha)

theorem abelian_cover_subpower_on (ha : AbelianSubpower) : GroupCoverSubpowerOn Abelian :=
  group_cover_subpower_on abelian_productClosed (abelian_group_subpower ha)

end LogRank
