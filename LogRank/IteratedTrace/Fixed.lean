module
public import LogRank.IteratedTrace.Main
public import LogRank.MultiplicativeWalk.Traces

/-! A fourth-root theorem for locally chosen sums of trace kernels. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}
variable {χ : I → X → Bool} {i : I} {M : X → Y → Bool}

open MultiplicativeWalk.Traces Real

lemma decompose {L : Fin k → Finset X} {g : X → Bool}
    (hh : Decomposition W A g (fun i => A ∩ L i)) (hw : W ≤ V) :
    Fits (cut V A L) A (fun x => sign (g x)) := by
  obtain ⟨w,hh,he⟩ := hh
  have hv : (∑ j, clip A (w j)) ∈ cut V A L :=
    Submodule.sum_mem _ fun j _ => mem_cut j (fits (hw (hh j).1) _) (hh j).2
  apply (fits hv A).congr
  intro x hx
  rw [Finset.sum_apply]
  simpa only [clip_apply,ite_eq_left hx] using he x hx

def augment (V : Space X) := V ⊔ Submodule.span ℝ ({1} : Set (X → ℝ))

lemma augment_const (V : Space X) (c : ℝ) : (fun _ => c) ∈ augment V := by
  have hh : (1 : X → ℝ) ∈ augment V :=
    (show Submodule.span ℝ ({1} : Set (X → ℝ)) ≤ augment V from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
  convert (augment V).smul_mem c hh using 1
  funext x
  simp

variable [Fintype X] [Fintype Y] {B₀ : Finset (Finset X)}

omit [Fintype Y] in
lemma augment_le (V : Space X) : finrank ℝ (augment V) ≤ finrank ℝ V + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq V
    (Submodule.span ℝ ({1} : Set (X → ℝ)))
  have hu : finrank ℝ (Submodule.span ℝ ({1} : Set (X → ℝ))) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  unfold augment
  omega

theorem fixed_play [NeZero k] (h : Fixed M V B₀ k) :
    Ready (fun R : B₀ => R.val) k (signs M) 1 univ univ (augment V) := by
  intro y _
  have hu : V ≤ augment V := le_sup_left
  constructor
  · by_cases hn : (univ : Finset X).Nonempty
    swap
    · exact (fits (augment_const V 0) univ).congr (fun x hx => (hn ⟨x,hx⟩).elim)
    rcases h univ hn y with ⟨b,hb⟩|⟨L,_,w,hw,hg⟩
    · exact (fits (augment_const V (sign b)) _).congr (fun x hx => congrArg sign (hb x hx).symm)
    apply (fits (hu (Submodule.sum_mem V (fun i (_ : i ∈ univ) => (hw i).1))) univ).congr
    exact fun x hx => (Finset.sum_apply _ _ _).trans (hg x hx)
  intro A _ hn
  rcases h A hn y with ⟨b,hb⟩|⟨L,hL,hg⟩
  · exact Or.inl ⟨sign b,fun x hx => congrArg sign (hb x hx)⟩
  refine Or.inr ⟨fun i => ⟨L i,(hL i).1⟩,fun i => (hL i).2,fun b => ?_⟩
  exact (decompose (L := L) hg hu).restrict (filter_subset _ _)

theorem fixed :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (M : X → Y → Bool) (V : Space X) (B : Finset (Finset X)) (d k : ℕ),
      1 ≤ k → finrank ℝ V ≤ d → Fixed M V B k →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤
        C * (((d:ℝ)+1) * log (2*(d+1))^21 * (k*log (2+B.card)))^(1/4:ℝ) := by
  obtain ⟨C,hC,hb⟩ := trace_bound
  refine ⟨C,hC,?_⟩
  intro X Y _ _ M V B d k hk hv hp
  have : NeZero k := ⟨by omega⟩
  have hh := hb _ k M (augment V) (d+1) 1 (by omega) le_rfl
    ((augment_le V).trans (Nat.succ_le_succ hv)) (fixed_play hp)
  simpa only [bound,Nat.cast_add,Nat.cast_one,mul_one,pow_one,Fintype.card_coe,
    show (3:ℝ)+1 = 4 by norm_num] using hh

end LogRank.IteratedTrace
