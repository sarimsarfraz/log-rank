module
public import LogRank.TangentArity.Short
public import LogRank.TangentArity.OneCut

/-! A single analytic correction serving all likelihood levels and all cuts. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second
open ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}
  {l : Outcome (bandWidth D S)} {s : Finset (Option (Fin m))}

set_option maxHeartbeats 750000 in
theorem prepare (g : Budget I m n p A m₀ S k q C D Z L Lr)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hu : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (ha : Scalar μ k 1 (u.copies m).v) :
    ∃ G : Measurement Bool I, (∀ i, Op (G.F i) 1) ∧
      -1 ≤ ((extend (Fin m → I) G).law (u.prod (u.copies m)).ensemble.state).E
        (penalty (log (S^p))) ∧
      Usual μ q 11996 (fun x => ∀ l : Outcome (bandWidth D S), l ≠ 0 →
        Ready (component u m l x (G.F false)) S p) := by
  let T := Tag (bandWidth D S) (Option (Fin m)) p
  have ht : (Fintype.card (Option (Fin m)):ℝ) ≤ S := by
    rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    exact g.count
  have he := fun t : T => one_cut g hop hm hreg hu hc ha t.1.property t.2.property.1 t.2.property.2
  choose H hH htr hf using he
  obtain ⟨G,hg,hd,hg'⟩ := simultaneous hu (u.copies m) (log_nonneg (one_le_pow₀ (n:=p) g.one))
    hH (L:=fun t => S^(10*t.2.val.card)) (fun t => pow_pos g.pos _) (g.tags_cost ht htr)
  refine ⟨G,hg,hd,?_⟩
  have h₀ := Usual.every (T:=T) (F:=fun t x => Fits (component u m t.1.val x (G.F false)) S p t.2.val) g.room (by decide : 100 ≤ 11996) (g.tags_le ht)
    (fun t => hf t _ (hg false) (hg' t))
  refine h₀.mono fun x hx h₁ l hl => ⟨component_op hx (hg false) (g.field l),?_⟩
  exact fun s hs ht' => h₁ (⟨l,hl⟩,⟨s,hs,ht'⟩)

end LogRank.TangentArity.Cut
