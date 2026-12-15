module
public import LogRank.Park.Regular
public import LogRank.Marton.Square
public import LogRank.Marton.Pair

/-! Posterior after revealing the sum of two independent labels. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

def total (x : G × G) := x.1+x.2

def given (p q : Law G) (x : G × G) :=
  (posterior (p.pair q) total x).push Prod.fst

variable (p q r s : Law G)

lemma sum_cond : condH (p.pair q) total Prod.fst = inter p q := by
  have hin : Function.Injective (fun x : G × G => (total x,x.1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change a+b = c+d at h₁
    change a = c at h₂
    exact Prod.ext h₂ (add_left_cancel (h₂ ▸ h₁ : c+b = c+d))
  have h := chain (p.pair q) total Prod.fst
  rw [H_of_inj _ hin,H_pair,show (p.pair q).push total = p ⊛ q from pair_sum _ _] at h
  unfold inter
  linarith

lemma H_given : (p.pair q).E (fun x => (given p q x).H) = inter p q := by
  rw [← sum_cond,condH_eq]
  rfl

lemma hidden_given (V : AddSubgroup G) :
    (p.pair q).E (fun x => hidden (given p q x) V) ≤ hidden p V := by
  let t := QuotientAddGroup.mk' V
  let z := fun x : G × G => t x.1
  have h := condH_mono (p.pair q) (F := fun x => (total x,z x)) (Z := z)
    (fun _ _ _ _ he => (Prod.mk.inj he).2) Prod.fst
  have hleft := chain (p.pair q) (fun x => (total x,z x)) Prod.fst
  have hright := chain (p.pair q) z Prod.fst
  have he : ((p.pair q).push fun x => ((total x,z x),x.1)).H =
      ((p.pair q).push fun x => (total x,x.1)).H := by
    exact H_push_eq _ (fun x y => by
      simp only [Prod.mk.injEq,z]
      exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,congrArg t u.2⟩,u.2⟩⟩)
  have hf : ((p.pair q).push fun x => (z x,x.1)).H = p.H := by
    rw [H_push_eq (g := Prod.fst) _ (fun x y => ?_),pair_fst]
    exact ⟨fun u => (Prod.mk.inj u).2,fun u => Prod.ext (congrArg t u) u⟩
  have hg : (p.pair q).push z = proj V p := push_fst p q t
  rw [he,chain,chain (p.pair q) total z,condH_eq,condH_eq] at hleft
  rw [hf,hg] at hright
  have hs (x : G × G) : proj V (given p q x) = (posterior (p.pair q) total x).push z :=
    push_comp _ _ _
  simp only [hidden,E_sub,hs]
  unfold given
  linarith only [h,hleft,hright]

end LogRank.Park
