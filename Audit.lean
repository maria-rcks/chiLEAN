import LeanCarta
/-!
# Axiom Audit

Run via `lake env lean Audit.lean` (invoked by `tools/audit.sh`).
Every headline theorem in LeanCarta must depend solely on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all.
-/

-- Kernel soundness
#print axioms Carta.dec_enc
#print axioms Carta.enc_injective
#print axioms Carta.Text.splice_bytes
#print axioms Carta.Text.has_sound
#print axioms Carta.Op.run_splice
#print axioms Carta.Article.ok_sound
#print axioms Carta.Article.always_sound

-- Full 1980-2026 constitutional replay & provenance
#print axioms Carta.all_ok
#print axioms Carta.all_accounted

-- 5-way mutation testing (4,471 mutants, 4,456 rejected, 0 in-force survivors)
#print axioms Carta.Tests.how_many
#print axioms Carta.Tests.none_survive_in_force
#print axioms Carta.Tests.fifteen_survive
#print axioms Carta.Tests.rejected_count

-- Cross-references & kernel-verified findings
#print axioms Carta.Refs.keyRefs_resolve
#print axioms Carta.Refs.art112_no_dangling_refs
#print axioms Carta.Findings.term_four_vs_six
#print axioms Carta.Findings.compulsory_vs_voluntary_t23
#print axioms Carta.Findings.typo_equilibro_t31
#print axioms Carta.Findings.intendente_in_four_active_provisions
#print axioms Carta.Findings.neurorights_a19

-- Formal constitutional models
#print axioms Carta.Article.follows_sound
#print axioms Carta.Days.class_struggle_ban
#print axioms Carta.Days.compulsory_vote_iff
#print axioms Carta.Days.presidential_term_partition
#print axioms Carta.Days.neurorights
#print axioms Carta.Amendment.stands_iff
#print axioms Carta.Amendment.two_step_quorum_collapse
#print axioms Carta.Amendment.chile_1980_quorum_collapse
#print axioms Carta.Amendment.camara_four_sevenths
#print axioms Carta.Amendment.senado_four_sevenths
#print axioms Carta.Exception.non_derogable_never_affected
#print axioms Carta.Exception.amparo_barred_1980_guaranteed_since_2005
#print axioms Carta.Congress.budget_auto_enacted_if_undispatched
#print axioms Carta.Congress.dfl_exceeding_year_invalid
#print axioms Carta.Transition.enclave_count_trajectory
#print axioms Carta.Transition.safeguard_count_trajectory
#print axioms Carta.Sunsets.dictatorship_transitories_derogated

-- Case studies
#print axioms Carta.Cases.QuorumParity.minVotes_spec
#print axioms Carta.Cases.QuorumParity.camara_parity
#print axioms Carta.Cases.CompulsoryVote.t23_contradicts_a15
#print axioms Carta.Cases.EmergencyLoop.unbounded_duration
#print axioms Carta.Cases.EmergencyLoop.exact_year_votes_halved
#print axioms Carta.Cases.ConstituentRemnants.thirty_two_expired_articles
#print axioms Carta.Cases.ConstituentRemnants.byte_share_of_chapterXV
#print axioms Carta.Cases.TransitoryBypass.transitory_bypasses_art65

-- Charter & reform bills
#print axioms Carta.republica_democratica
#print axioms Carta.Vote16.a13_fits
#print axioms Carta.CleanDeadLaw.a130_fits
