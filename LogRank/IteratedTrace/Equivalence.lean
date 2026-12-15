module
public import LogRank.IteratedTrace.Main
public import LogRank.MultiplicativeWalk.Equivalence

/-! A logarithmic number of iterated trace moves characterizes log-rank. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}


variable {M : X → Y → Bool}

/-- The size parameter bounds the number of moves, the traces per move
and the bits to name one trace. The space has dimension below 2^h. -/
def Realization [Fintype X] (M : X → Y → Bool) (b : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (D : I → Finset X) (V : Space X)
    (k h : ℕ) (_ : NeZero k),
    1 ≤ h ∧ h ≤ b ∧ k ≤ b ∧ logs (Fintype.card I) ≤ b ∧ finrank ℝ V < 2^h ∧
    ∀ y, Play D k (column (signs M) y) h univ V

def GameConjecture : Prop :=
  ∃ C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
    Realization M (C * logs (rank M)^p)

theorem Realization.protocol [Fintype X] [Fintype Y] (hp : Realization M b) :
    Protocol M (12*b^3) := by
  obtain ⟨I,hI,D,V,k,h,_,hh,hb,hk,hN,hd,ha⟩ := hp
  have ht : Ready D k (signs M) h univ univ V := fun y _ => ha y
  have he : finrank ℝ V < (2^1)^h*(0+1) := by simpa
  apply (reduced ht le_rfl hh (Finish.zero _) he).mono
  rw [show 12*b^3 = 0+6*b*b*2^1*b by ring]
  gcongr

theorem realize [Fintype X] [Fintype Y] (hp : Protocol M c) : Realization M (c+4) := by
  obtain ⟨I,hI,χ,V,hN,hd,hh⟩ := MultiplicativeWalk.converse M c hp
  have ha := (hh (c+2)).adaptive (by omega)
  refine ⟨I × Bool,inferInstance,levels χ,V,2,c+2,inferInstance,by omega,by omega,
    by omega,?_,?_,fun y => MWBridge.play (ha y)⟩
  · apply Nat.clog_le_of_le_pow
    rw [Fintype.card_prod,Fintype.card_bool,pow_add]
    have : 0 < 2^c := by positivity
    omega
  rw [pow_add]
  have : 0 < 2^c := by positivity
  omega

theorem game_iff : Switching.SignConjecture ↔ GameConjecture := by
  constructor
  · rintro ⟨C,p,h⟩
    refine ⟨C+4,p,?_⟩
    intro X Y _ _ M
    have hb := Nat.one_le_pow p _ (logs_pos (rank M))
    have hh := realize (h M)
    obtain ⟨I,hI,D,V,k,l,nk,hl,hu,hk,hN,hv,hp⟩ := hh
    have ht : C*logs (rank M)^p+4 ≤ (C+4)*logs (rank M)^p := by rw [add_mul]; omega
    exact ⟨I,hI,D,V,k,l,nk,hl,hu.trans ht,hk.trans ht,hN.trans ht,hv,hp⟩
  rintro ⟨C,p,h⟩
  refine ⟨12*C^3,p*3,?_⟩
  intro X Y _ _ M
  have hp := (h M).protocol
  rw [mul_pow,← pow_mul,← mul_assoc] at hp
  exact hp

end LogRank.IteratedTrace
