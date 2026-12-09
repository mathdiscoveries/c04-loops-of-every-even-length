/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.PaperDraft3

/-!
# Complete Unified Pure-Kernel Axiom Verification Audit for `C04EvenLoops` (Draft 3)

Prints the Lean 4 kernel axioms used by 100% of public theorems across `C04EvenLoops`
(`Defs`, `Criterion`, `Finiteness`, `MirrorContrast`, `Witness12AndSmall`,
`UnimodularCensus12`, `Census36`, `Main`, and `PaperDraft3` — `182` core theorems + `11`
Draft 3 alignment and sanity theorems = `193` audited public theorems and lemmas). A clean pure-kernel
audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
never any non-standard or compiler-trust axioms.
-/

-- Defs.lean (31 public theorems)
#print axioms C04EvenLoops.v2_zero
#print axioms C04EvenLoops.v2_of_odd
#print axioms C04EvenLoops.v2_two_mul
#print axioms C04EvenLoops.v2_two_pow_mul
#print axioms C04EvenLoops.two_pow_v2_dvd
#print axioms C04EvenLoops.two_pow_v2_mul_oddPart
#print axioms C04EvenLoops.oddPart_mod_two
#print axioms C04EvenLoops.oddPart_pos
#print axioms C04EvenLoops.v2_and_oddPart_eq_of_mul_odd
#print axioms C04EvenLoops.v2_pos_of_even
#print axioms C04EvenLoops.stepNumOf_pos_and_even
#print axioms C04EvenLoops.stepNumOf_cast_int
#print axioms C04EvenLoops.stepExpOf_pos
#print axioms C04EvenLoops.isOddPair_stepOf
#print axioms C04EvenLoops.isOddPair_stepOf_iterate
#print axioms C04EvenLoops.stepOf_eq_pair
#print axioms C04EvenLoops.two_pow_stepExpOf_mul_next
#print axioms C04EvenLoops.stepOf_and_exp_of_eq
#print axioms C04EvenLoops.halvingPatternOf_length
#print axioms C04EvenLoops.halvingPatternOf_getElem
#print axioms C04EvenLoops.matQ_nil
#print axioms C04EvenLoops.matQ_cons
#print axioms C04EvenLoops.matQ_append
#print axioms C04EvenLoops.matQ_singleton
#print axioms C04EvenLoops.matQ_concat
#print axioms C04EvenLoops.det_matN
#print axioms C04EvenLoops.det_matQ
#print axioms C04EvenLoops.isUnimodular_iff_denomD
#print axioms C04EvenLoops.halvingPatternOf_valid
#print axioms C04EvenLoops.lucas_eq_fib_add
#print axioms C04EvenLoops.two_mul_card_le_of_isIndepSetCycle

-- Criterion.lean (55 public theorems)
#print axioms C04EvenLoops.matQ_eq_matListProd
#print axioms C04EvenLoops.matListProd_ofFn_apply
#print axioms C04EvenLoops.succFin_prevFin
#print axioms C04EvenLoops.prevFin_succFin
#print axioms C04EvenLoops.succFin_injective
#print axioms C04EvenLoops.matListProd_ofFn_trace
#print axioms C04EvenLoops.trace_matQ_eq_indepSetSum
#print axioms C04EvenLoops.two_pow_div_indepSetSum
#print axioms C04EvenLoops.two_pow_div_trace_matQ
#print axioms C04EvenLoops.length_le_sum_of_valid
#print axioms C04EvenLoops.denomD_mod_two_pow
#print axioms C04EvenLoops.trace_matQ_rotate
#print axioms C04EvenLoops.denomD_rotate
#print axioms C04EvenLoops.isUnimodular_rotate
#print axioms C04EvenLoops.indepSetSum_reverse
#print axioms C04EvenLoops.trace_matQ_reverse
#print axioms C04EvenLoops.denomD_reverse
#print axioms C04EvenLoops.isUnimodular_reverse
#print axioms C04EvenLoops.matN_four_swap
#print axioms C04EvenLoops.card_indepSetsPath
#print axioms C04EvenLoops.card_indepSetsCycle_eq_lucas
#print axioms C04EvenLoops.matQQ_eq_map_int
#print axioms C04EvenLoops.trace_matQQ
#print axioms C04EvenLoops.det_matQQ
#print axioms C04EvenLoops.matP_nil
#print axioms C04EvenLoops.matP_cons
#print axioms C04EvenLoops.trace_matP
#print axioms C04EvenLoops.det_matP
#print axioms C04EvenLoops.det_one_sub_matP
#print axioms C04EvenLoops.forwardStepQ_apply
#print axioms C04EvenLoops.forwardWalkQ_eq_affine
#print axioms C04EvenLoops.matQQ_nonneg
#print axioms C04EvenLoops.matQQ_pos
#print axioms C04EvenLoops.matP_pos
#print axioms C04EvenLoops.transVecQ_nonneg
#print axioms C04EvenLoops.transVecQ_pos
#print axioms C04EvenLoops.backwardStepZ_eq_affine
#print axioms C04EvenLoops.backwardWalkZ_eq_affine
#print axioms C04EvenLoops.forwardStepQ_backwardStepZ
#print axioms C04EvenLoops.forwardWalkQ_backwardWalkZ
#print axioms C04EvenLoops.matM_mul_matP_single
#print axioms C04EvenLoops.matMProd_mul_matP
#print axioms C04EvenLoops.det_one_sub_matMProd_of_unimodular
#print axioms C04EvenLoops.one_sub_matP_mul_cayley_inv
#print axioms C04EvenLoops.stepOf_iterate_eq_forwardWalkQ
#print axioms C04EvenLoops.cycle_fixed_point_forwardWalkQ
#print axioms C04EvenLoops.cycle_unique_of_denomD_ne_zero
#print axioms C04EvenLoops.backwardWalkZ_odd
#print axioms C04EvenLoops.forwardWalk_matches_stepOf
#print axioms C04EvenLoops.unimodular_criterion
#print axioms C04EvenLoops.unimodular_criterion_even
#print axioms C04EvenLoops.unimodular_criterion_odd
#print axioms C04EvenLoops.unimodular_odd_no_pos_cycle
#print axioms C04EvenLoops.combinatorial_implies_even_loops
#print axioms C04EvenLoops.even_loops_implies_infinite_cycles

-- Finiteness.lean (11 public theorems)
#print axioms C04EvenLoops.cycle_len_one_pos
#print axioms C04EvenLoops.cycle_len_one_neg
#print axioms C04EvenLoops.sign_law
#print axioms C04EvenLoops.sign_law_pos
#print axioms C04EvenLoops.sign_law_neg
#print axioms C04EvenLoops.two_pow_sum_gt_three_pow
#print axioms C04EvenLoops.finite_cycles_of_length
#print axioms C04EvenLoops.finite_primitive_cycles_of_length
#print axioms C04EvenLoops.carry_lemma_nat
#print axioms C04EvenLoops.carry_lemma_int
#print axioms C04EvenLoops.unimodular_sum_le

-- MirrorContrast.lean (9 public theorems)
#print axioms C04EvenLoops.eleven_dvd_two_pow_add_seven
#print axioms C04EvenLoops.eleven_mul_mirrorParam
#print axioms C04EvenLoops.mirrorParam_mod_eight
#print axioms C04EvenLoops.mirrorParam_ge_five
#print axioms C04EvenLoops.matQ_mirror_five
#print axioms C04EvenLoops.trace_matQ_mirror_five
#print axioms C04EvenLoops.denomD_mirror_five
#print axioms C04EvenLoops.mirror_five_cycle
#print axioms C04EvenLoops.mirror_infinite_five_cycles

-- Witness12AndSmall.lean (26 public theorems)
#print axioms C04EvenLoops.matMulNkNat_toMatrix
#print axioms C04EvenLoops.matMulNat_toMatrix
#print axioms C04EvenLoops.matProdNatAux_toMatrix
#print axioms C04EvenLoops.matProdNat_toMatrix
#print axioms C04EvenLoops.traceNat_eq
#print axioms C04EvenLoops.denomDNat_eq
#print axioms C04EvenLoops.isUnimodularBool_iff
#print axioms C04EvenLoops.isPrimitiveBool_iff
#print axioms C04EvenLoops.isPrimitiveCycle_of_primitive_pattern
#print axioms C04EvenLoops.checkStepsMinAux_sound
#print axioms C04EvenLoops.checkCycleWithMinBool_sound
#print axioms C04EvenLoops.oddPartFuel_sound
#print axioms C04EvenLoops.walkFast_sound
#print axioms C04EvenLoops.small_loop_1
#print axioms C04EvenLoops.small_loop_2
#print axioms C04EvenLoops.small_loop_54
#print axioms C04EvenLoops.small_loop_29
#print axioms C04EvenLoops.worked_example_3_5
#print axioms C04EvenLoops.length2_rational_examples
#print axioms C04EvenLoops.smallest_12_cycle
#print axioms C04EvenLoops.smallest_12_cycle_table
#print axioms C04EvenLoops.smallest_12_cycle_linear_closure
#print axioms C04EvenLoops.reversal_twin_12_cycle
#print axioms C04EvenLoops.indepSet_12_exact
#print axioms C04EvenLoops.k12_exponent_mutations_break_D1
#print axioms C04EvenLoops.k12_neighbor_perturbations_collapse

-- UnimodularCensus12.lean (19 public theorems)
#print axioms C04EvenLoops.indepSetSum_mono
#print axioms C04EvenLoops.unimodular_trace_lower_bound
#print axioms C04EvenLoops.exists_rotate_last_max
#print axioms C04EvenLoops.matPowN1_eq_matProdNat
#print axioms C04EvenLoops.matProdNat_append
#print axioms C04EvenLoops.matProdNat_concat
#print axioms C04EvenLoops.v2Fuel_two_pow
#print axioms C04EvenLoops.pow2Safe_eq
#print axioms C04EvenLoops.checkLastUnimodular_sound
#print axioms C04EvenLoops.dfsCheck_sound
#print axioms C04EvenLoops.unimodular_classification_of_dfs
#print axioms C04EvenLoops.no_unimodular_L2
#print axioms C04EvenLoops.no_unimodular_L4
#print axioms C04EvenLoops.no_unimodular_L6
#print axioms C04EvenLoops.no_unimodular_L8
#print axioms C04EvenLoops.no_unimodular_L10
#print axioms C04EvenLoops.no_unimodular_even_le_10
#print axioms C04EvenLoops.unimodular_L12_classification
#print axioms C04EvenLoops.unimodular_cycles_L12_exact

-- Census36.lean (22 public theorems)
#print axioms C04EvenLoops.step_iterate_mod_of_cycle
#print axioms C04EvenLoops.orbits_disjoint_of_ne_min_or_len
#print axioms C04EvenLoops.checkLoopWitness_sound
#print axioms C04EvenLoops.lexLtBool_iff
#print axioms C04EvenLoops.witnessLexLt_trans
#print axioms C04EvenLoops.isLexSorted_append
#print axioms C04EvenLoops.checkLexChunks_sound
#print axioms C04EvenLoops.isLexSorted_pairwise
#print axioms C04EvenLoops.chunksAll333_flatten
#print axioms C04EvenLoops.check_loopsAll333_bool
#print axioms C04EvenLoops.loopsAll333_length
#print axioms C04EvenLoops.all_333_loops_verified
#print axioms C04EvenLoops.all_333_loops_pairwise_disjoint
#print axioms C04EvenLoops.exists_primitive_unimodular_cycle_even_12_to_36
#print axioms C04EvenLoops.headline_L36_cycle
#print axioms C04EvenLoops.loops22_length
#print axioms C04EvenLoops.table1_verified_counts_and_mins
#print axioms C04EvenLoops.checkRevPartnersAux_sound
#print axioms C04EvenLoops.mem_loops22_of_getLoops22Chunk
#print axioms C04EvenLoops.checkRev22Chunk_sound
#print axioms C04EvenLoops.reversal_closure_12_to_22
#print axioms C04EvenLoops.length2_small_patterns_classification

-- Main.lean (9 public theorems)
#print axioms C04EvenLoops.main_thm1_trace_formula
#print axioms C04EvenLoops.main_thm1_unimodular_criterion
#print axioms C04EvenLoops.main_thm2_sign_law_and_jensen
#print axioms C04EvenLoops.main_thm2_per_length_finiteness
#print axioms C04EvenLoops.main_thm2_unimodular_sum_cap
#print axioms C04EvenLoops.main_prop3_mirror_five_cycles
#print axioms C04EvenLoops.main_four_small_loops
#print axioms C04EvenLoops.main_prop4_witness_12_and_census_le_12
#print axioms C04EvenLoops.main_prop5_all_333_even_cycles_through_36

-- PaperDraft3.lean (11 public theorems)
#print axioms C04EvenLoops.sanity_oddPart_24
#print axioms C04EvenLoops.sanity_step_3_5
#print axioms C04EvenLoops.sanity_lucas_12
#print axioms C04EvenLoops.sanity_denomD_k12
#print axioms C04EvenLoops.unimodular_odd_neg_rat_fixed_point
#print axioms C04EvenLoops.paper_thm1_criterion
#print axioms C04EvenLoops.paper_thm2_finiteness
#print axioms C04EvenLoops.paper_prop3_mirror_contrast
#print axioms C04EvenLoops.paper_prop4_witness_12_and_census_le_12
#print axioms C04EvenLoops.loopsAll333_per_length_bounds
#print axioms C04EvenLoops.paper_prop5_census_36
