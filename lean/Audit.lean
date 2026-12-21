import KernelCore
import WGPolynomial
/-! Structural probability and representation-theoretic reductions. -/
#print TotalProduct.Estimates
#print TotalProduct.OrdinaryEstimates
#print TotalProduct.TensorTest.Tetra
#print TP144.SpinIntegerCheck
#print TP144.RotIntegerCheck
#check TotalProduct.kernel_score
#check TotalProduct.candidates_maximize
#check TotalProduct.full_conditional
#check TotalProduct.exclude_other
#check TP144.classify_iff
#print axioms TotalProduct.orders_card
#print axioms TotalProduct.outcome_allowed
#print axioms TotalProduct.allowed_iff
#print axioms TotalProduct.allowed_card
#print axioms TotalProduct.ways_total
#print axioms TotalProduct.prob_total
#print axioms TotalProduct.prob_zero
#print axioms TotalProduct.D_attained
#print axioms TotalProduct.abelian_D
#print axioms TotalProduct.conj_sum
#print axioms TotalProduct.allowed_even
#print axioms TotalProduct.D_iso
#print axioms TotalProduct.regular_decomp
#print axioms TotalProduct.Irrep.sum_commutator
#print axioms TotalProduct.regular_multiplicity
#print axioms TotalProduct.regular_mass_dvd
#print axioms TotalProduct.regular_mass_le_half
#print axioms TotalProduct.coeff_trace_character
#print axioms TotalProduct.sum_rep_outcome
#print axioms TotalProduct.norm_char_le
#print axioms TotalProduct.bias_coeff
#print axioms TotalProduct.fourier
#print axioms TotalProduct.D_fourier_bound
#print axioms TotalProduct.scale_pow
#print axioms TotalProduct.upper_iff
#print axioms TotalProduct.tight_iff
#print axioms TotalProduct.TensorTest.no_overlap
#print axioms TotalProduct.TensorTest.tetra_dvd
#print axioms TotalProduct.TensorTest.degree_two_le_half
#print axioms TotalProduct.TensorTest.saturated_profile
#print axioms TotalProduct.TensorTest.derived_quaternion
#print axioms TotalProduct.TensorTest.D_eq_two_biases
#print axioms TotalProduct.Irrep.degree_dvd
#print axioms TotalProduct.weighted
#print axioms TotalProduct.bound_saturated
#print axioms TotalProduct.strict_of_gap
#print axioms TotalProduct.ordinary_strict
#print axioms TotalProduct.sizeFacts
#print axioms TotalProduct.candidate_iff
#print axioms TotalProduct.candidate_of_saturated
#print axioms TotalProduct.witness_D
#print axioms TotalProduct.kernel_score
#print axioms TotalProduct.full_conditional
#print axioms TotalProduct.exclude_other
#print axioms TotalProduct.candidates_maximize
#print axioms TotalProduct.Irrep.sum_norm_overlap_sq
#print axioms TotalProduct.Irrep.deleted_product
#print axioms TotalProduct.Irrep.deleted_exp
#print axioms TotalProduct.Irrep.remove_scalar
#print axioms TotalProduct.Irrep.deleted_symmetric
#print axioms TotalProduct.Irrep.entry_schur
#print axioms TotalProduct.Irrep.grouped_bound
#print axioms TP144.classify_iff
#print axioms TP144.iso_iff
#print axioms TP144.derivedEquiv
#print axioms TP144.centralZ_transitive
#print axioms TP144.outcome_equiv
#print axioms TP144.ways_mini
#print axioms TP144.D_equiv
#print axioms TP144.S_mul
#print axioms TP144.T_mul
#print axioms TP144.trace_compressed
#print axioms TP144.witness_coeff_exact
#print axioms TP144.Qu.eval2_iff
#print axioms TP144.Rot.eval3_iff
#print axioms TP144.Rot.eval3_answer
#print axioms TP144.spin_of_check
#print axioms TP144.rot_of_check
#print axioms Polar.trace_pow_balanced2
#print axioms Polar.trace_pair
#print axioms Polar.Three.H_entry
#print axioms Four.answer_eq
#print axioms TotalProduct.Irrep.exists_frame
#print axioms TotalProduct.Fock.coeff_grouped
#print axioms TotalProduct.Irrep.coefficient_bound
#print axioms TotalProduct.Irrep.normalized_bound
#print axioms TotalProduct.Irrep.overlap_eq_entry
#print axioms TotalProduct.TensorTest.rotation_bias
#print axioms TotalProduct.TensorTest.saturation_iff
#print axioms TotalProduct.TensorTest.mass24
#print axioms TotalProduct.TensorTest.mass48
#print axioms TP144.Rot.eval3_total_iff
#print axioms TP144.candidates_distinct
