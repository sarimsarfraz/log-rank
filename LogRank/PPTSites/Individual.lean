module
public import LogRank.PPTSites.Products

/-! Restriction and exchange of a single position in a colored family. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Sites

variable {X : Type} {B S R U : X → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]

variable (G : State (System A B S))

lemma one_left (j : X) (s : S j) : (one G j s).leftMarg = G.leftMarg := by
  apply State.ext
  ext a b
  simp only [State.leftMarg_apply,one_apply]
  rw [← Equiv.sum_comp (isolate B j s).symm (fun v => G.A (a,v) (b,v)),
    Fintype.sum_prod_type]
  rfl

lemma marginal_left (e : ∀ j, R j ↪ S j) :
    (marginal G e).leftMarg = G.leftMarg := by
  apply State.ext
  ext i j
  simp only [State.leftMarg_apply,marginal_apply]
  rw [← Equiv.sum_comp (merge B e) (fun x => G.A (i,x) (j,x)),Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] in
lemma others_iff (j : X) (s : S j) (x y : System A B S) :
    ((atSite A B j s).symm x).2 = ((atSite A B j s).symm y).2 ↔
    (∀ t, t ≠ s → x.2 j t = y.2 j t) ∧ ∀ k, k ≠ j → x.2 k = y.2 k := by
  rw [atSite_symm,atSite_symm,Prod.mk.injEq]
  exact ⟨fun h => ⟨fun t ht => congrFun h.1 ⟨t,ht⟩,fun k hk => congrFun h.2 ⟨k,hk⟩⟩,
    fun h => ⟨funext fun t => h.1 _ t.property,funext fun k => h.2 _ k.property⟩⟩

lemma one_marginal (e : ∀ j, R j ↪ S j) (j : X) (s : R j) :
    one (marginal G e) j s = one G j (e j s) := by
  rw [one,marginal,State.retain_retain,one]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change (((atSite A B j s).symm ((split A B e).symm x).1).2,
      ((split A B e).symm x).2) =
    (((atSite A B j s).symm ((split A B e).symm y).1).2,
      ((split A B e).symm y).2) ↔ _
  rw [Prod.mk.injEq,others_iff,others_iff]
  constructor
  · rintro ⟨⟨hs,hk⟩,hout⟩
    have hr (k : X) := (Site.away_iff (e k) (x.2 k) (y.2 k)).mp (congrFun hout k)
    constructor
    · intro t ht
      by_cases h : t ∈ Set.range (e j)
      · obtain ⟨t,rfl⟩ := h
        exact hs t (fun h => ht (congrArg _ h))
      · exact hr _ _ h
    · intro k h
      funext t
      by_cases he : t ∈ Set.range (e k)
      · obtain ⟨t,rfl⟩ := he
        exact congrFun (hk k h) t
      · exact hr _ _ he
  · rintro ⟨hs,hk⟩
    refine ⟨⟨fun t ht => hs _ (fun h => ht ((e j).injective h)),
      fun k h => funext fun r => congrFun (hk _ h) (e k r)⟩,?_⟩
    funext k r
    by_cases h : k = j
    · subst k
      exact hs _ (fun h => r.property ⟨s,h.symm⟩)
    · exact congrFun (hk _ h) r.val

lemma one_move (σ : ∀ j, Equiv.Perm (S j)) (j : X) (s : S j) :
    one (G.pull (move A B σ).symm) j s = one G j (σ j s) := by
  rw [one,State.retain_pull,one]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change ((atSite A B j s).symm (reorder σ x)).2 =
    ((atSite A B j s).symm (reorder σ y)).2 ↔ _
  rw [others_iff,others_iff]
  constructor
  · rintro ⟨hs,hk⟩
    constructor
    · intro t ht
      obtain ⟨u,rfl⟩ := (σ j).surjective t
      exact hs u (fun h => ht (congrArg _ h))
    · intro k h
      funext t
      obtain ⟨u,rfl⟩ := (σ k).surjective t
      exact congrFun (hk k h) u
  · rintro ⟨hs,hk⟩
    exact ⟨fun t ht => hs _ (fun h => ht ((σ j).injective h)),
      fun k h => funext fun t => congrFun (hk k h) (σ k t)⟩

variable {G}

lemma Symmetric.one (h : Symmetric G) (j : X) (s t : S j) : one G j s = one G j t := by
  let σ := Function.update (fun i => Equiv.refl (S i)) j (Equiv.swap s t)
  have hs : σ j s = t := by simp [σ]
  have hx : G.pull (move A B σ).symm = G := State.ext (Matrix.ext (h (fun k => (σ k).symm)))
  simpa only [hx,hs] using one_move G σ j s

end Sites
end LogRank.PPT
