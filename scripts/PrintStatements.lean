module

public import Solution
public import SpecAudit
public import SpecAudit.FiniteOutputs

/-!
Read the actual constants and theorem types in the pinned environment.
Run after the default Lake build, from lean-repo.
  lake env lean scripts/PrintStatements.lean
-/

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs true

#print Matrix.rank
#print LogRank.Protocol
#print LogRank.JointRectangle
#print LogRank.tangentRate
#print LogRank.TangentBound
#check @LogRank.tangent_bound
#print axioms LogRank.tangent_bound

#print LogRank.PaperAudit.Tree
#print LogRank.PaperAudit.Tree.height
#print LogRank.PaperAudit.Tree.run
#check @LogRank.PaperAudit.attainable
#print LogRank.PaperAudit.D
#print LogRank.PaperAudit.readBit
#print LogRank.ScaleAsymptotic.MatrixRectangle
#print LogRank.TangentAudit.Literal
#check @LogRank.tangent_literal
#print axioms LogRank.tangent_literal
#print LogRank.TangentAudit.ZeroOne
#check @LogRank.tangent_zero_one
#print axioms LogRank.tangent_zero_one

#print LogRank.TangentAudit.Transcripts.Message
#print LogRank.TangentAudit.Transcripts.Transcript
#print LogRank.TangentAudit.Transcripts.Plan
#print LogRank.TangentAudit.Transcripts.emit
#print LogRank.TangentAudit.Transcripts.head
#print LogRank.TangentAudit.Transcripts.after
#print LogRank.TangentAudit.Transcripts.play
#check @LogRank.TangentAudit.Transcripts.play.eq_1
#check @LogRank.TangentAudit.Transcripts.play.eq_2
#print LogRank.TangentAudit.Transcripts.Statement
#check @LogRank.TangentAudit.Transcripts.direct
#print axioms LogRank.TangentAudit.Transcripts.direct

#check @LogRank.challenge
#print axioms LogRank.challenge
#print TextbookProtocol
#print TextbookProtocol.depth
#print TextbookProtocol.eval
#check @TextbookProtocol.depth.eq_1
#check @TextbookProtocol.depth.eq_2
#check @TextbookProtocol.depth.eq_3
#check @TextbookProtocol.eval.eq_1
#check @TextbookProtocol.eval.eq_2
#check @TextbookProtocol.eval.eq_3
#check @textbook_stretched_exp_log_rank
#print axioms textbook_stretched_exp_log_rank
#check @textbook_coloring
#print axioms textbook_coloring
#print LogRank.sign
#print LogRank.productMatrix
#check @LogRank.tangent_products
#print axioms LogRank.tangent_products
#check @LogRank.tangent_groups
#print axioms LogRank.tangent_groups
#check @LogRank.tangent_finite_outputs
#print axioms LogRank.tangent_finite_outputs
