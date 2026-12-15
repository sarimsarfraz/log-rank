# Verification status

Checkpoint 2026-12-14 00:04 UTC. All three addition bounds, the unrestricted
subpower theorem and the stronger unrestricted tangent bound have complete
proofs. The tables refer to the 3,222 local modules imported by Solution,
counting Solution itself. Work in progress outside this graph is excluded.

| Claim | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Real sign rank equals Fourier sparsity | LogRank.rank_identity | passed | passed |
| Character tree to two-party protocol | LogRank.CharacterTree.protocol | passed | passed |
| Normalized convolution-square inverse theorem | LogRank.inverse_theorem | passed | passed |
| Binary subpolynomial parity tree | LogRank.xor_subpower | passed | passed |
| Finite abelian character tree and protocol | LogRank.abelian_subpower | passed | passed |
| Near-linear XOR lifting | LogRank.xor_lifting | passed | passed |
| All total Boolean matrices, exp(C log(2+r)^(1−c)) | LogRank.tangent_bound | passed | passed |
| Public transcript and rectangle partition | LogRank.TangentAudit.Transcripts.direct | passed | passed |
| Independent proof across dimension scales | LogRank.scale_bound | passed | passed |
| Unrestricted subpower communication | LogRank.general_subpower | passed | passed |
| Literal matrices with minimum binary tree cost | LogRank.PaperAudit.paper, LogRank.PaperAudit.paper_subpower | passed | passed |
| Covers by products of abelian subgroups | LogRank.abelian_cover | passed | passed |
| Two private maps with separate covers | LogRank.abelian_cover_on | passed | passed |

| Additional verified claim | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Arbitrary-scale array inverse theorem | LogRank.array_inverse | passed | passed |
| Complex and real rank identities | LogRank.complex_rank_identity, LogRank.real_rank_identity | passed | passed |
| Finite range, complex outputs | LogRank.finite_range_subpower | passed | passed |
| Commuting two-sided translations | LogRank.bilateral | passed | passed |
| Class two, odd central quotient order | LogRank.odd_class_two | passed | passed |
| Class two, odd commutator orders | LogRank.odd_commutators | passed | passed |
| Covers by class-two subgroups with central halves | LogRank.halves_cover | passed | passed |
| Communication reduction assuming cheap cosets and inheritance | LogRank.group_protocol_of_cosets | passed | passed |
| Existence of complete finite unitary tables | LogRank.GroupEntropy.table_exists | passed | passed |

| Finite-group analysis | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Inverse theorem with small images | LogRank.group_inverse | passed | passed |
| Active degree sum bounded by real rank | LogRank.GroupEntropy.Table.degree_le_real_rank | passed | passed |
| Merged blocks and lost images | LogRank.GroupEntropy.Table.fold_estimate | passed | passed |
| Inheritance under translated restriction | LogRank.GroupEntropy.Table.images_cut | passed | passed |
| Resampling error | LogRank.GroupEntropy.Table.cost_bound | passed | passed |
| Finite tensor and Ramsey contradiction | LogRank.GroupTests.impossible | passed | passed |
| High and low norm descent | LogRank.GroupBranch.high_step, LogRank.GroupEntropy.Table.bias_step | passed | passed |
| Monochromatic coset | LogRank.GroupBranch.descent | passed | passed |
| Largest active image attained | LogRank.GroupBranch.sizes_max | passed | passed |
| Multiplication matrix with image parameter | LogRank.group_bound, LogRank.finite_group | passed | passed |

| Nilpotent and cyclic bounds | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Two-sided cyclic test | LogRank.GroupEntropy.Table.transfer_relation, LogRank.GroupEntropy.Table.eigen_order | passed | passed |
| Log image size from class and order | LogRank.Nilpotent.image_bound_of_order, LogRank.Nilpotent.active_images | passed | passed |
| Uniform and fixed class | LogRank.nilpotent_uniform, LogRank.nilpotent_subpower | passed | passed |
| Growing class | LogRank.nilpotent_growing | passed | passed |
| Ordered covers | LogRank.nilpotent_cover_subpower, LogRank.nilpotent_cover_subpower_on | passed | passed |

| Quantitative ingredients | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Squarefree coefficient bound | LogRank.squarefree_coefficient_bound | passed | passed |
| Ordinary complex and real polynomial squares | LogRank.complex_coefficient_bound, LogRank.real_coefficient_bound | passed | passed |
| Noise information lower bound | LogRank.Heat.Kernel.truncH_le_info | passed | passed |
| Truncated entropy with weak coordinates | LogRank.Heat.weak_bound | passed | passed |
| Strong positions and lists | LogRank.Stretched.few_strong, LogRank.Stretched.book_miss | passed | passed |

| Explicit quantitative bounds | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Asymmetric short observations and posterior gap | LogRank.Heat.short_bound, LogRank.Heat.Rows.gap_bound | passed | passed |
| Collisions and polynomial squares | LogRank.Stretched.rare_collision, LogRank.Stretched.square_upper, LogRank.Stretched.compare_squares | passed | passed |
| Convolution and threshold | LogRank.Stretched.convolution, LogRank.stretched_threshold | passed | passed |
| Arbitrary arrays | LogRank.quantitative_array_inverse | passed | passed |
| Exponent 3/4 for parity and character trees | LogRank.xor_stretched, LogRank.abelian_stretched | passed | passed |
| Ordered covers | LogRank.abelian_cover_stretched_on, LogRank.abelian_cover_stretched | passed | passed |
| Finite outputs | LogRank.complex_range_stretched, LogRank.real_range_stretched | passed | passed |

| Finite solvable group ingredients | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Entropy and stable subgroup detection | LogRank.Interaction.hidden_list, LogRank.Interaction.orbit_cost, LogRank.Interaction.dual_detector | passed | passed |
| Twists and matching | LogRank.Interaction.Clifford.twist_transport, LogRank.Interaction.matching_detector | passed | passed |
| Size and index refinements | LogRank.Interaction.Solvable.order_bound, LogRank.Interaction.Refine.small_refinement | passed | passed |
| Tensor cancellation | LogRank.Interaction.Tensor.kernel_test, LogRank.Interaction.Tensor.global_cancel | passed | passed |
| Fixed-factor tests and intertwiners | LogRank.Interaction.Tensor.fixed_test, LogRank.Interaction.Tensor.fixed_subnormal, LogRank.Interaction.Tensor.fixed_factors | passed | passed |
| Degree potential on subgroups | LogRank.GroupEntropy.Table.degree_fold_estimate, LogRank.GroupEntropy.Table.degree_fold_violation | passed | passed |
| Small coefficient norm in solvable groups | LogRank.Solvable.low, LogRank.Solvable.low_poly | passed | passed |

| Character products and decoding | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Irreducible products, eigenvalue orders | LogRank.CharacterMonoid.Key.letter_add, LogRank.CharacterMonoid.order_tensor | passed | passed |
| Long products on a subgroup | LogRank.CharacterMonoid.Data.typical | passed | passed |
| Collision, separation and recovery | LogRank.CharacterMonoid.conflict, LogRank.CharacterMonoid.Data.separated, LogRank.CharacterMonoid.Data.decoder | passed | passed |
| Short observations on finite commutative monoids | LogRank.MonoidHeat.weak_bound, LogRank.MonoidHeat.short_bound | passed | passed |
| Choice of length and few strong coordinates | LogRank.MonoidRows.select_scale, LogRank.MonoidRows.few_J | passed | passed |
| Algebraic support via duplication | LogRank.MonoidTest.tensor_size, LogRank.MonoidTest.duplicate, LogRank.MonoidTest.usable_support | passed | passed |

| Solvable groups of unrestricted derived length | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Tensor support, product and moments | LogRank.MonoidTest.test_key_product, LogRank.MonoidTest.test_second | passed | passed |
| Polynomial comparison | LogRank.SolvableSquare.square_lower, LogRank.SolvableSquare.square_upper | passed | passed |
| Inverse estimate | LogRank.solvable_inverse | passed | passed |
| Monochromatic left coset | LogRank.solvable_coset | passed | passed |
| Protocols, including arbitrary nilpotency class | LogRank.solvable_stretched, LogRank.nilpotent_stretched, LogRank.solvable_subpower | passed | passed |
| Ordered covers and private maps | LogRank.solvable_cover_stretched_on, LogRank.solvable_cover_stretched, LogRank.solvable_cover_subpower_on, LogRank.solvable_cover_subpower | passed | passed |

| Partial matrices and finite balancing | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Rank-preserving extension on integer boxes | LogRank.Flat.interior_extension, LogRank.Flat.extension_sharp | passed | passed |
| Protocols on integer boxes | LogRank.Flat.box_stretched, LogRank.Flat.square_box_stretched | passed | passed |
| Hankel and Toeplitz protocols | LogRank.Flat.hankel_stretched, LogRank.Flat.toeplitz_stretched | passed | passed |
| Arbitrary-field fractional rectangle covers | LogRank.Fractional.rank_bound_weights, LogRank.Fractional.rank_polynomial | passed | passed |
| One-letter loss and pair lists | LogRank.MarkedRows.loss_bound, LogRank.MarkedRows.pair_list | passed | passed |
| Finite entropy maximization | LogRank.Balance.deriv_potential, LogRank.Balance.fixed | passed | passed |
| Finite insertion comparison | LogRank.BalanceWalk.additivity, LogRank.Balance.field_lower, LogRank.Balance.amplitudes | passed | passed |
| Change of measure and list pruning | LogRank.Balance.factor, LogRank.BalanceBook.total_energy, LogRank.BalanceBook.prune_miss | passed | passed |

| Marked records and exponent two thirds | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Stable list and record recovery | LogRank.BalanceBook.exists_book, LogRank.MarkedRows.good_book | passed | passed |
| Conditional pairs, usable positions and slot selection | LogRank.MarkedRows.balanced_records, LogRank.MarkedRows.exists_usable, LogRank.MarkedRows.slot_exists | passed | passed |
| Deterministic local tests | LogRank.LocalRecord.localize, LogRank.LocalRecord.equal_tests | passed | passed |
| Polynomial contradiction | LogRank.MarkedPoly.impossible, LogRank.MarkedPoly.impossible_key | passed | passed |
| Restriction, solvable inverse theorem and threshold | LogRank.TwoThirds.restriction, LogRank.TwoThirds.inverse, LogRank.TwoThirds.threshold | passed | passed |
| Solvable and nilpotent multiplication matrices | LogRank.solvable_two_thirds, LogRank.nilpotent_two_thirds, LogRank.solvable_coset_two_thirds | passed | passed |
| Ordered covers | LogRank.solvable_cover_two_thirds, LogRank.solvable_cover_two_thirds_on | passed | passed |
| Finite outputs | LogRank.solvable_real_two_thirds, LogRank.solvable_complex_two_thirds | passed | passed |
| Integer boxes, rectangular Hankel and Toeplitz matrices | LogRank.Flat.boxes_two_thirds, LogRank.Flat.squares_two_thirds, LogRank.Flat.hankel_two_thirds, LogRank.Flat.toeplitz_two_thirds | passed | passed |
| Products with full popularity | LogRank.Fractional.product_rank_on, LogRank.Fractional.product_rank, LogRank.Fractional.full_popular_two_thirds | passed | passed |

| Sharper array and tree estimates | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Stability and cancellation lists | LogRank.Scalar.stable, LogRank.Scalar.lists_of_small | passed | passed |
| Scalar marked experiment | LogRank.Scalar.obstruction, LogRank.Scalar.window | passed | passed |
| Quadratic logarithmic threshold for all larger scales | LogRank.quadratic_threshold, LogRank.quadratic_array_inverse | passed | passed |
| Parity depth and character queries at exponent two thirds | LogRank.xor_two_thirds, LogRank.abelian_two_thirds | passed | passed |
| Finite-output character queries | LogRank.real_range_two_thirds, LogRank.complex_range_two_thirds | passed | passed |

| Sparse products and tensor powers | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Rank-controlled completion for dense products | Fractional.dense_completion, Fractional.dense_rank_polynomial | passed | passed |
| Sparse popular products in solvable groups | Fractional.sparse_popular | passed | passed |
| Relative entropy and data processing for singular states | PowersEntropy.State.rel_dpi, PowersEntropy.Measurement.dpi | passed | passed |
| Entropy of copies and comparison with independent draws | PowersEntropy.diminishing, PowersEntropy.split_comparison | passed | passed |
| Full-dimensional regularization and tensor rank | PowersRegular.full_dimension, PowersRank.adaptRows | passed | passed |
| Short tensor growth and entropy under spectral pinching | PowersBlocks.short_rank, PowersBlocks.Compression.entropy | passed | passed |

| Tensor rank reduction and protocols | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Loss in a compressed spectral block | PowersBlocks.Spectrum.v_le, PowersBlocks.Second.increment | passed | passed |
| Measurement cost and entropy deficits | PowersBlocks.Second.trace_budget, PowersBlocks.Second.step, PowersBlocks.long_ensemble | passed | passed |
| Heavy half-rank set or tensor growth | LogRank.tensor_rank_reduction | passed | passed |
| Deterministic rank peeling | PowersPeel.direct, PowersPeel.peel, PowersPeel.iterate | passed | passed |
| Hereditary savings and communication | LogRank.hereditary_tensor_power, LogRank.hereditary_tensor_subpower | passed | passed |
| Original tensor span assuming Powers.CubeRoot | LogRank.tensor_bound_of_cube_root, LogRank.fixed_tensor_bound_of_cube_root | passed | passed |

| Group structure and rectangle estimates | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Two coset packings | Sections.two_packings, Sections.coset_bound | passed | passed |
| Primitive quotient and subnormal refinement | Sections.primitive_quotient, Sections.refinement | passed | passed |
| Self-centralizing subgroup and order estimate | Sections.self_centralizing, Sections.Core.order | passed | passed |
| Support of a constituent on commuting perfect factors | Sections.support_size, Sections.active_bound | passed | passed |
| Intertwiner transfer on a large component orbit | ComponentTest.transfer | passed | passed |
| Adaptive regularization | SongZhang.regularization | passed | passed |
| Simultaneous mixed estimate | SongZhang.mixed | passed | passed |
| Transport and potential decrease | SongZhang.Gram.overlap | passed | passed |

| Communication with bounded simple sections | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Orbit counting and multiple types | Sections.total_count, Sections.orbit_count, Sections.many_types | passed | passed |
| Translation of intertwiners to a restriction test | ComponentTest.branch | passed | passed |
| Unit vector with an explicitly bounded orbit | ComponentVector.small_unit_vector | passed | passed |
| Fixed subgroup and subnormal tests | Sections.fixed_test, Sections.fixed_subnormal | passed | passed |
| Generalized inverse estimate | SectionDescent.inverse | passed | passed |
| Protocol and constant left coset | LogRank.section_two_thirds, LogRank.section_coset_two_thirds | passed | passed |
| Terminal extraction and deduction from rectangle estimates | SongZhang.Gram.last, SongZhang.bridge_total | passed | passed |

| Arbitrary sign matrices and tensor powers | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Entropy and simultaneous predictors | SongZhang.Gram.entropy_bound, SongZhang.Gram.binary_risk | passed | passed |
| Gaussian prediction and transport | SongZhang.Gram.Expand.Sequence.expansion, SongZhang.Gram.Points.transport | passed | passed |
| Metric refinement and termination | SongZhang.Gram.System.refine_anchor, SongZhang.Gram.Engine.finish | passed | passed |
| Monochromatic rectangle theorem | SongZhang.Gram.rectangles | passed | passed |
| General cube-root bound for any two distinct real values, including rank zero | SongZhang.cube_root_total | passed | passed |
| Tensor powers of the original matrix | LogRank.tensor_power_bound, LogRank.fixed_tensor_power_bound | passed | passed |
| Change of Boolean encoding at every tensor degree | PowersRank.encoded_power, PowersRank.compare_blocks | passed | passed |
| Tensor powers for arbitrary real encodings | LogRank.tensor_power_arbitrary, LogRank.fixed_tensor_power_arbitrary | passed | passed |
| Hereditary theorems for arbitrary encodings, including rank one | LogRank.hereditary_tensor_power_arbitrary, LogRank.hereditary_tensor_subpower_arbitrary | passed | passed |

| Group actions and transfer | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Ordered covers and finite ranges | LogRank.section_cover_two_thirds_on, LogRank.section_real_two_thirds, LogRank.section_complex_two_thirds | passed | passed |
| Transfer through a nonlinear parametrization | Charts.pull_rank, Charts.protocol, Charts.factor | passed | passed |
| Deduction assuming PolynomialCharts | LogRank.finite_group_of_charts | passed | passed |
| A small number of marked points from log index | AltIndex.marked | passed | passed |
| A tuple-fixed vector in an ordinary representation | AltTuple.tuple | passed | passed |
| Low-degree projective actions on a product | AltProjective.lift_pi, AltProjective.descend_pi | passed | passed |
| A fixed network of locally even permutations | PermutationNetwork.network_sharp | passed | passed |

| Finite groups and parametrizations | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Alternating automorphisms and compatible complements | AltAut.split, AltAut.quotient, Chief.series_exists | passed | passed |
| Simultaneous translates of adaptive observations | Coordinate.Reads.space, Charts.Width.same_mul | passed | passed |
| A finite abelian source for every alternating layer | AltChart.product, AltChart.layer | passed | passed |
| Lower-type action on a perfect preimage | AltSlots.inherits, AltSlots.fixed_away, AltSlots.Copies.descend_pi | passed | passed |
| Low-index subgroups inherit a composition profile | Chief.Profile.low_index_sharp | passed | passed |
| Quotients above normal subgroups of prescribed profile | RelativeNormalizer.bound_of_threshold, RelativeNormalizer.bound | passed | passed |
| Composition profile from degree tests on one group | LocalProfile.profile | passed | passed |
| Polynomial width through arbitrarily many layers | Layers.step, Layers.prefix_cost, Layers.total | passed | passed |
| Unconditional protocol for alternating and bounded-order composition factors | LogRank.composition_two_thirds, LogRank.composition_two_thirds_on | passed | passed |
| Uniform protocol when all nonabelian composition factors are alternating | LogRank.alternating_two_thirds | passed | passed |
| Reduction assuming SimpleOrderBound | LogRank.polynomial_charts_of_simple_order, LogRank.finite_group_of_simple_order | passed | passed |
| Reduction assuming SimpleOrderQuadratic | LogRank.finite_group_of_quadratic_order | passed | passed |

| Claim | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Degree test restricted to d ≤ r² | LogRank.degree_two_thirds | passed | passed |
| Quadratic degree or alternating on each factor | LogRank.quadratic_factor_two_thirds | passed | passed |
| Projective linear and symplectic cases | LogRank.listed_two_thirds | passed | passed |
| Classical models and their central images | LogRank.classical_two_thirds | passed | passed |
| Standard special unitary model | LogRank.ClassicalDegree.standard_order | passed | passed |
| Suzuki and small Ree central images | LogRank.SuzukiFactor.separated, LogRank.SmallReeFactor.separated | passed | passed |
| Separation bound for arbitrary faithful unitary degree | LogRank.Separation.size_le | passed | passed |
| Conjugacy classes of differences | LogRank.Difference.count | passed | passed |
| Mixed structural hypotheses on composition factors | LogRank.structural_two_thirds | passed | passed |
| All-group reduction assuming SimpleStructure | LogRank.finite_group_of_structure | passed | passed |
| Direct products with index and restriction tests | LogRank.CosetCharts.product_two_thirds | passed | passed |
| Product image followed by a subgroup | LogRank.CosetCharts.split_two_thirds | passed | passed |

| Claim | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Arbitrary row-wise recoding of finite-range matrices | LogRank.Alphabet.recode | passed | passed |
| Binary recoding of rectangular complex matrices | LogRank.Alphabet.binary | passed | passed |
| Finite-alphabet near-linear XOR lifting | LogRank.xor_alphabet_lifting | passed | passed |
| Finite-alphabet XOR parity-tree bound | LogRank.xor_alphabet_two_thirds | passed | passed |
| Finite-alphabet bit encoding on finite abelian groups | LogRank.abelian_alphabet_two_thirds | passed | passed |
| Real and complex outputs for structural factors | LogRank.structural_real_alphabet, LogRank.structural_alphabet | passed | passed |
| Ordered products with two private covers | LogRank.structural_cover_two_thirds_on | passed | passed |
| Finite alphabets with exchange of indices once | LogRank.structural_real_alphabet_cover, LogRank.structural_alphabet_cover | passed | passed |
| Finite alphabets assuming simple order bound | LogRank.alphabets_of_simple_order | passed | passed |
| One suborbit in a primitive action | LogRank.CosetCharts.orbital_two_thirds | passed | passed |
| Finite-field Witt decomposition | LogRank.ClassicalDegree.witt | passed | passed |
| Nonsingular quadratic forms in all dimensions | LogRank.StructuralFactor.of_nonsingular | passed | passed |
| Simplicity of PSL for dimensions at least three | LogRank.ActualLinear.psl_simple | passed | passed |
| Arbitrary GL, SL, PGL and PSL over finite fields | LogRank.ActualLinear.linear_two_thirds | passed | passed |
| Products and series with the stated linear factors | LogRank.ActualLinear.product_two_thirds, LogRank.ActualLinear.series_two_thirds | passed | passed |
| Three simultaneous tests for each octonion model | LogRank.OctonionFactor.certificates | passed | passed |

| Ordered paths and concrete groups | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Private-output rectangle conversion | LogRank.Ordered.Rank.explicit | passed | passed |
| Scalar and vector ordered sums | LogRank.Ordered.ordered_sums, LogRank.Ordered.ordered_vector_sums | passed | passed |
| Exponent 2k−1 for fixed k ≥ 2 | LogRank.Ordered.improved_sums | passed | passed |
| Private dictionaries and weighted rectangles | LogRank.Ordered.dictionary, LogRank.Ordered.signed_rectangles | passed | passed |
| Disjoint partitions and bounded-height equivalences | LogRank.Ordered.partition_iff, LogRank.Ordered.sign_iff_bounded_height | passed | passed |
| Cospherical paths | LogRank.Ordered.Sphere.fine_fixed_dimension | passed | passed |
| Line-free algebraic constraints | LogRank.OrderedAlgebraic.improved_lifted, LogRank.OrderedAlgebraic.improved_intrinsic | passed | passed |
| Strictly convex graphs and bounded runs on cylinders | LogRank.Switching.convex_graph_protocol, LogRank.Switching.runs_endpoint | passed | passed |
| Equivalences for switching cylinders and graph varieties | LogRank.Switching.switching | passed | passed |
| Explicit E₈ and large Ree central quotients | LogRank.Exceptional.e8_cover, LogRank.Exceptional.large_ree_cover | passed | passed |
| Symplectic groups and extensions | LogRank.ActualSymplectic.symplectic_two_thirds, LogRank.ActualSymplectic.series_two_thirds | passed | passed |
| Groups with composition factors in the concrete list | LogRank.concrete_two_thirds | passed | passed |
| Conditional reduction from concrete classification | LogRank.finite_group_of_concrete_classification | passed | passed |

| Length-independent protocols and obstructions | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Earliest nonzero rows bounded by rank | LogRank.SpanWalk.sparse | passed | passed |
| Ordered search under two rank bounds | LogRank.SpanWalk.locate | passed | passed |
| Simultaneous area and density guarantee | LogRank.SpanWalk.retain | passed | passed |
| Witness from a prescribed time | LogRank.SpanWalk.higher | passed | passed |
| No length cost for finite-dimensional increment spans | LogRank.SpanWalk.dimension_sums | passed | passed |
| Scalar-projection variant and degree k+1 at fixed k ≥ 2 | LogRank.SpanWalk.projected_sums, LogRank.SpanWalk.polynomial_cost | passed | passed |
| Separate spans of rank-one factors | LogRank.SpanWalk.separated | passed | passed |
| Spheres and intrinsic algebraic constraints | LogRank.SpanWalk.sphere, LogRank.SpanWalk.intrinsic | passed | passed |
| Unique chords and strictly convex graphs | LogRank.SpanWalk.chords, LogRank.SpanWalk.convex_graph | passed | passed |
| Unbounded length and Boolean signed-rectangle walks | LogRank.SpanWalk.dimension_iff, LogRank.SpanWalk.sign_walk_iff | passed | passed |
| Public row traces and private decision lists | LogRank.Trace.explicit, LogRank.Trace.decision_lists | passed | passed |
| Odd number of full-support common zeros | LogRank.Transversal.supported_odd | passed | passed |
| Quadratic signs on degree-d transversals | LogRank.Transversal.obstruction | passed | passed |
| Weighted choices of sensitive blocks | LogRank.MixedSampling.obstruction | passed | passed |

| Private walks, sparse AND and inverse semigroups | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Two support witnesses and one elimination | LogRank.PrivateWalk.certify, LogRank.PrivateWalk.step | passed | passed |
| Joint private step and interval protocols | LogRank.PrivateWalk.private_sums, LogRank.PrivateWalk.arbitrary_displacement | passed | passed |
| Degree k for every admissible list at once, k ≥ 2 | LogRank.PrivateWalk.polynomial_cost, LogRank.PrivateWalk.universal | passed | passed |
| Private geometric walks and quadratic unique-chord cost | LogRank.PrivateWalk.sphere, LogRank.PrivateWalk.intrinsic, LogRank.PrivateWalk.chords | passed | passed |
| Private signed and weighted characterizations | LogRank.PrivateWalk.signed_iff, LogRank.PrivateWalk.weighted_iff | passed | passed |
| Mixed rank-weighted AND polynomials | LogRank.MixedAnd.mixed, LogRank.MixedAnd.mixed_weighted, LogRank.MixedAnd.mixed_zero_one | passed | passed |
| Private coefficients on a downward closed domain | LogRank.MixedAnd.private_range, LogRank.MixedAnd.private_and | passed | passed |
| Intersection dictionaries and closures | LogRank.MixedAnd.dictionary_equivalence, LogRank.MixedAnd.intersection_rows | passed | passed |
| Full inverse semigroup product in any injective real encoding | LogRank.inverse_bare, LogRank.inverse_encoded | passed | passed |
| Trivial maximal groups and small conjugation orbits | LogRank.inverse_bare_aperiodic, LogRank.inverse_orbits | passed | passed |
| Equivalence with finite-group bounds | LogRank.inverse_bare_polylog, LogRank.inverse_bare_two_thirds | passed | passed |
| Symmetric inverse monoid and order-preserving partial bijections | LogRank.rook_two_thirds, LogRank.planar_rook_polylog | passed | passed |

| Rank reductions and Boolean polynomial audits | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Adaptive and private multiplicative paths | LogRank.MultiplicativeWalk.reduction, LogRank.MultiplicativeWalk.adaptive_root_bound | passed | passed |
| Fixed and changing dictionaries of traces | LogRank.MultiplicativeWalk.Traces.fixed_bound, LogRank.MultiplicativeWalk.Traces.adaptive_bound | passed | passed |
| Original path equivalence | LogRank.MultiplicativeWalk.sign_iff_paths | passed | passed |
| Dyadic schedule without log dimension overhead | LogRank.IteratedTrace.dyadic_tradeoff, LogRank.IteratedTrace.adaptive_tradeoff | passed | passed |
| Optimized exponents for iterated traces and sign paths | LogRank.IteratedTrace.trace_bound, LogRank.IteratedTrace.paths_bound | passed | passed |
| Connected columns, polynomial functions and local traces | LogRank.IteratedTrace.connected, LogRank.IteratedTrace.polynomial_bound, LogRank.IteratedTrace.fixed | passed | passed |
| Iterated trace criterion for sign log-rank | LogRank.IteratedTrace.game_iff | passed | passed |
| Average-rank compression and sharpness | LogRank.BinaryPencil.average_compression, LogRank.BinaryPencil.strict_compression, LogRank.BinaryPencil.sharp | passed | passed |
| Counterexample and corrected common-output cost | LogRank.BinaryPencil.readout_counterexample, LogRank.BinaryPencil.list_recovery | passed | passed |
| Quadratic phases and higher-degree recovery | LogRank.BinaryPencil.quadratic_phase, LogRank.BinaryPencil.recover_any | passed | passed |
| Full-support transversal obstruction through degree seven | LogRank.Transversal.shadow_bound, LogRank.Transversal.seven | passed | passed |

| Private coordinates, local moves and transversal residues | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Bounded matching and representative tests | LogRank.PrivateDegree.Tests.hitting, LogRank.PrivateDegree.Tests.representatives | passed | passed |
| Sensitivity, mistakes and width | LogRank.PrivateDegree.Degree.sensitivity, LogRank.PrivateDegree.Certificate.mistake, LogRank.PrivateDegree.private_sensitive_width | passed | passed |
| Private degree protocols | LogRank.PrivateDegree.private_degree, LogRank.PrivateDegree.private_degree_width | passed | passed |
| Abelian, direct product and solvable slices | LogRank.MixedInput.mixed_addition, LogRank.MixedInput.mixed_common, LogRank.MixedInput.direct_product, LogRank.MixedInput.varying_solvable | passed | passed |
| Joint affine packing | LogRank.MixedInput.Affine.Family.packing | passed | passed |
| Parity obstruction and stronger residue tests | LogRank.Transversal.odd_obstruction, LogRank.Transversal.modulo_four, LogRank.Transversal.modulo_eight, LogRank.Transversal.equal_fifteen | passed | passed |
| Finite exponential factorization and separated alphabet | LogRank.ShortMoves.Factors.kernel, LogRank.ShortMoves.rectangle, LogRank.ShortMoves.alphabet | passed | passed |
| Short-move criteria | LogRank.ShortMoves.antichains, LogRank.ShortMoves.balanced | passed | passed |

| Matching polytope, geometry and query bounds | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Perfect matching support, tight sets and convex hull | LogRank.Matching.supported, LogRank.Matching.transfer, LogRank.Matching.polytope | passed | passed |
| Cubic dimension estimate and rainbow count | LogRank.Matching.potential, LogRank.Matching.vertices, LogRank.Matching.rainbow_bound | passed | passed |
| Compression and 3b-edge score certificates | LogRank.Matching.representatives, LogRank.Matching.certificates | passed | passed |
| Unconditional private evaluation | LogRank.Matching.evaluation, LogRank.Matching.affine_evaluation | passed | passed |
| Boolean and signed row hulls | LogRank.Matching.boolean_rows, LogRank.Matching.sign_rows | passed | passed |
| Isotropic short moves | LogRank.ShortMoves.disagreement, LogRank.ShortMoves.one_sixth | passed | passed |
| Sign locus size and communication | LogRank.Tangent.sign_cardinality, LogRank.Tangent.sign_protocol | passed | passed |
| Disjoint gates and repeated layers | LogRank.Gates.NegativeGates.query_degree, LogRank.Gates.Layers.query_degree | passed | passed |
| Degree-sixteen transversal obstruction | LogRank.Transversal.mixed_sixteen, LogRank.Transversal.equal_sixteen | passed | passed |

| General matrices and supporting results | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Fixed points on simplices and compact convex sets | LogRank.Brouwer.simplex_fixed, LogRank.Brouwer.fixed_point | passed | passed |
| Trace norm, Powers–Størmer and Procrustes inequalities | LogRank.ScaleNuclear.polar, LogRank.ScaleNuclear.powers_stormer, LogRank.ScaleNuclear.procrustes | passed | passed |
| Stable factorization and rectangle dichotomy | LogRank.ScaleBalance.stable_factorization, LogRank.ScaleBalance.dichotomy | passed | passed |
| Simultaneous scalar and mixed regularization | LogRank.ScaleTransfer.regularization | passed | passed |
| Wick formula and reduction to the homogeneous square | LogRank.ScaleAlgebra.wick, LogRank.ScaleAlgebra.graded_of_homogeneous | passed | passed |
| Heavy rectangle under every joint law | LogRank.Protocol.joint | passed | passed |
| Scale and subpower bounds **conditional on the model and graded square** | LogRank.ScaleBridge.of_model, LogRank.ScaleBridge.subpower_of_model | passed | passed |

Both inputs of this intermediate implication have been proved. See the
[proof guide](LogRank/ScaleBridge/README.md) and [complete proof](LogRank/ScaleBridge/Complete.lean).

| Pencils and finite slice tests | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Cover, operator, relative and product comparisons **assuming linear transfer** | LogRank.ScaleCuts.pencils | passed | passed |
| Random-sign moment bound for symmetric matrices | LogRank.ScaleSigns.moment_bound | passed | passed |
| Rectangular operator bound and mixed-test variance | LogRank.ScaleSigns.khintchine, LogRank.ScaleSigns.block_variance | passed | passed |
| A short gauge controlling every real slice under the stated regularization and block bounds | LogRank.ScaleSlice.Setting.gauge | passed | passed |

See the [finite proofs and their hypotheses](LogRank/ScaleSlice/README.md).
The gauge conclusion concerns an abstract family of blocks.

| Tensor squares and weighted cuts | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Homogeneous and graded nuclear lower bounds | LogRank.ScaleAlgebra.nuclear_tensorSquare, LogRank.ScaleAlgebra.nuclear_square_all | passed | passed |
| Scale and unrestricted subpower **assuming only the joint model** | LogRank.ScaleBridge.scale_of_joint_model, LogRank.ScaleBridge.subpower_of_joint_model | passed | passed |
| Truncation and single-position subtraction | LogRank.ScaleWeight.approximate, LogRank.ScaleWeight.one_cut | passed | passed |
| Simultaneous regularization of complex product complements | LogRank.ScaleProduct.regular_products | passed | passed |
| Residual signal and recovery under the stated phase and replacement bounds | LogRank.ScaleAssemble.Family.signal, LogRank.ScaleAssemble.Family.recover | passed | passed |

See the [tensor argument](LogRank/ScaleAlgebra/README.md) and
[weighted cut argument](LogRank/ScaleWeight/README.md).

| Correlation after subtraction | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Combining product gauges **assuming product transfer** | LogRank.ScaleJoin.joined | passed | passed |
| Simultaneous conditioning and one common complex direction | LogRank.ScaleAssemble.Family.condition, LogRank.ScaleAssemble.select_phase | passed | passed |
| Fixed-parameter extraction and its numerical margins | LogRank.ScaleAssemble.extract_point, LogRank.ScalePrice.Data.margins | passed | passed |
| Full extraction **assuming product transfer** | LogRank.ScalePrice.extraction | passed | passed |
| All five estimates **assuming product and linear transfer** | LogRank.ScalePrice.estimates | passed | passed |

[The constants and quantifiers](LogRank/ScalePrice/README.md) are
uniform in the dimensions, input law and requested accuracy.

| Unconditional transfer and local model steps | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Finite packing and common samples | LogRank.ScaleTransfer.Coord.finite_packing, LogRank.ScaleTransfer.Coord.finite_sample | passed | passed |
| Price selection, bundle principle and division | LogRank.ScaleTransfer.Coord.choose_price, LogRank.ScaleTransfer.Coord.bundle_principle, LogRank.ScaleTransfer.Coord.division | passed | passed |
| Real-data product and linear transfer | LogRank.ScaleTransfer.transfer | passed | passed |
| All five estimates and extraction with no transfer assumptions | LogRank.ScaleCuts.all_estimates, LogRank.ScaleCuts.extract | passed | passed |
| Fitting the correction and compressing a coefficient under explicit size bounds | LogRank.ScaleModel.WeakPlan.corrects, LogRank.ScaleModel.compression | passed | passed |
| Quantitative truncation and fitting costs | LogRank.ScaleNumbers.shrink, LogRank.ScaleNumbers.FitBudget.ready | passed | passed |

The [transfer proof](LogRank/ScaleTransfer/README.md) discharges both
transfer hypotheses in the preceding tables. The [local model steps](LogRank/ScaleModel/README.md)
supply the correction and compression arguments for the joint model.

| Algebraic comparison and one-step parameters | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Symmetric embedding and both Gram identities | LogRank.ScaleFock.embed_symmetric, LogRank.ScaleFock.embed_gram, LogRank.ScaleFock.square_gram | passed | passed |
| Affine comparison from the real Stein estimate | LogRank.ScaleAffine.affine | passed | passed |
| Simultaneous parameters under the explicit frame bounds | LogRank.ScaleStep.Frame.numeric, LogRank.ScaleStep.step | passed | passed |

See the [polynomial embedding](LogRank/ScaleFock/README.md),
[affine recurrence](LogRank/ScaleAffine/README.md) and
[one-step certificate](LogRank/ScaleStep/README.md). The joint model below uses
all three ingredients.

| Dimension iteration and general communication | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Test of the discrepancy and the real Stein identity | LogRank.ScaleModel.gap_test, LogRank.ScaleModel.prepared_stein | passed | passed |
| A covariance valid through all later changes of law | LogRank.ScaleModel.scenarioComparison, LogRank.ScaleModel.advance | passed | passed |
| Terminal regularization and reconstruction | LogRank.ScaleTerminal.terminal, LogRank.ScaleIteration.promise | passed | passed |
| Schedule and polynomial model with both Grams | LogRank.ScalePass.schedule, LogRank.ScaleModel.model, LogRank.joint_model | passed | passed |
| Common model for a finite family in coefficient form | LogRank.ScaleCommon.common_model | passed | passed |
| Unrestricted scale and subpower bounds | LogRank.scale_bound, LogRank.general_subpower | passed | passed |
| All multiplication matrices and finite restrictions | LogRank.all_groups_subpower, LogRank.all_products_subpower | passed | passed |
| Zero–one and sign matrices at their own ranks | LogRank.scale_zero_one, LogRank.scale_sign | passed | passed |
| Large-rank rate and uniform little-o comparison | LogRank.scale_large_rank, LogRank.scale_little_o | passed | passed |
| Actual path costs and encoding equivalence | LogRank.PaperAudit.Tree.budget_iff_cost, LogRank.PaperAudit.equivalence, LogRank.PaperAudit.subpower_equivalence | passed | passed |
| Growth limitation of this scalar rate | LogRank.PaperAudit.rate_limitation, LogRank.PaperAudit.polylog_limitation | passed | passed |

See [the joint model](LogRank/ScaleModel/README.md), [the schedule](LogRank/ScalePass/README.md),
[the general proof](LogRank/ScaleBridge/README.md) and [the statement audit](LogRank/PaperAudit/README.md).

| Independent semantics and Gaussian expectations | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Actual character image and minimum fixed bit charge | LogRank.QueryAudit.count_eq, LogRank.QueryAudit.bits_iff | passed | passed |
| Subset masks, actual executions and optimal budgets | LogRank.QueryAudit.parity_iff, LogRank.QueryAudit.character_iff, LogRank.QueryAudit.same_depth | passed | passed |
| Literal Walsh support and real rank | LogRank.QueryAudit.walsh_eq, LogRank.QueryAudit.walsh_rank, LogRank.QueryAudit.literal_rank | passed | passed |
| Equivalent formulations and all three minimum-cost bounds | LogRank.QueryAudit.xor, LogRank.QueryAudit.abelian, LogRank.QueryAudit.lifting | passed | passed |
| Explicit estimates with literal signs | LogRank.QueryAudit.xor_explicit, LogRank.QueryAudit.abelian_explicit | passed | passed |
| Circular complex Gaussian monomial and polynomial integrals | LogRank.ScaleGaussian.circular_moments, LogRank.ScaleGaussian.integral_aeval | passed | passed |
| Bochner expectation of the word matrix | LogRank.ScaleGaussian.word_integral | passed | passed |
| Simultaneous Gaussian model with the transfer exponent | LogRank.ScaleGaussian.common_model, LogRank.ScaleGaussian.transfer_and_model | passed | passed |

See [the query proof](LogRank/QueryAudit/README.md) and
[the Gaussian normalization](LogRank/ScaleGaussian/README.md).

| Real unit signals and arbitrary auxiliary programs | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Positive contraction for two singular covariances | LogRank.TangentStates.clip | passed | passed |
| Dimension-sensitive rare-effect comparison | LogRank.TangentStates.comparison | passed | passed |
| Intermediate spectral tail and far moment | LogRank.TangentStates.Rare.tail, LogRank.TangentStates.halfMoment_le | passed | passed |
| Negative and positive log tails | LogRank.TangentStates.negative_tail, LogRank.TangentStates.Input.positive_tail | passed | passed |
| Logarithmic Hilbert–Schmidt estimate | LogRank.TangentStates.Input.logarithmic | passed | passed |
| Fractional trace estimate | LogRank.TangentStates.Input.trace_bound | passed | passed |
| Reverse comparison and all accuracies | LogRank.TangentStates.effect_tail, LogRank.TangentStates.Input.rare | passed | passed |

See the [two-state argument](LogRank/TangentStates/README.md) for
the exact concentration normalization and dimension thresholds.

| Tangent estimates and reductions | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Change of law, entropy, normalization | LogRank.TangentShift.nuclear_change, LogRank.TangentShift.entropy_abs, LogRank.TangentShift.normalized_scalar | passed | passed |
| One-sided relative square estimate | LogRank.TangentAlgebra.one_sided | passed | passed |
| Projected square implies relative variation | LogRank.TangentResidual.projected | passed | passed |
| Balanced initial data and conditional reduction | LogRank.TangentBalance.prepare, LogRank.TangentBalance.rectangles | passed | passed |
| Bounded metric and exact weighted transport | LogRank.TangentSeed.metric, LogRank.TangentSeed.Metric.transport | passed | passed |
| Variance at the start of a block | LogRank.TangentSeed.prepare | passed | passed |
| Clipping, stability and gain under perturbations | LogRank.TangentSeed.Certificate.persist, LogRank.TangentSeed.Metric.on_law | passed | passed |
| Trace norm accumulation and doubling criterion | LogRank.TangentSeed.nuclear_join, LogRank.TangentSeed.Metric.increment, LogRank.TangentSeed.doubling | passed | passed |

The [block proof](LogRank/TangentRun/README.md) supplies the exclusion
used in [balancing](LogRank/TangentBalance/README.md), with [accumulation](LogRank/TangentSeed/README.md)
on the support of the terminal law.

| Graded trials, schedule and communication reduction | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Programmed rotation estimate | LogRank.TangentQuantum.rotations | passed | passed |
| Normalized monomial product and physical projection | LogRank.TangentFock.intertwine, LogRank.TangentFock.mix_op | passed | passed |
| Trial identities and quadratic remainder | LogRank.TangentFock.step_gram, LogRank.TangentFock.bad_step | passed | passed |
| Per-grade energy updates | LogRank.TangentFock.grade_energy, LogRank.TangentFock.projected_energy | passed | passed |
| Uniform choice of a trial schedule | LogRank.TangentBudget.choices | passed | passed |
| Change of law, variance and common event | LogRank.TangentBudget.Checks.restrict, LogRank.TangentBudget.Checks.keep | passed | passed |
| Protocol and joint-law mass assuming the rectangle estimate | LogRank.TangentBridge.bound | passed | passed |

The [protocol reduction](LogRank/TangentBridge/README.md) makes the
saving explicit in terms of the threshold exponent. The [complete
proof](LogRank/TangentRun/Complete.lean) supplies all hypotheses.

| Tangent operator and deterministic trial | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Spectral self-test and uniform bound | LogRank.TangentQuantum.Bands.self_test, LogRank.TangentQuantum.Bands.raw_bound | passed | passed |
| Compression and relative growth | LogRank.TangentQuantum.Program.rank, LogRank.TangentQuantum.Bands.relative_growth | passed | passed |
| Product and dual estimates | LogRank.TangentQuantum.leibniz_rms, LogRank.TangentQuantum.dual_estimate | passed | passed |
| Common operator and rotations | LogRank.TangentQuantum.quantum | passed | passed |
| Initial conditions in monomial coordinates | LogRank.TangentFront.prepare, LogRank.TangentFront.start_bad | passed | passed |
| Simultaneous estimates from a reusable test | LogRank.TangentPoint.pointwise | passed | passed |
| Top-grade vanishing and projected dimension | LogRank.TangentSpan.Control.top, LogRank.TangentSpan.Control.width_bad | passed | passed |
| Rule for a full tensor square | LogRank.TangentArray.Supported.product, LogRank.TangentArray.first_estimate | passed | passed |
| Compressed update and conditional trial | LogRank.TangentSpan.Update.advance, LogRank.TangentArray.trial | passed | passed |

See [the operator](LogRank/TangentQuantum/README.md) and
[the trial](LogRank/TangentArray/README.md) for their distinct hypotheses.

| Block iteration, conditional on the reusable test search | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Rectangular growth and clipping | LogRank.TangentClip.relative, LogRank.TangentClip.clipping | passed | passed |
| Payoff and preparation | LogRank.TangentClip.pairing, LogRank.TangentRun.prepare | passed | passed |
| Gain for every affordable terminal law | LogRank.TangentRun.Prefix.gain, LogRank.TangentRun.Prefix.next | passed | passed |
| Iteration on changing row spaces and doubling | LogRank.TangentRun.play, LogRank.TangentRun.finish | passed | passed |
| Exclusion via the terminal upper bound | LogRank.TangentRun.run_blocks, LogRank.TangentRun.impossible | passed | passed |
| Search implies the stronger uniform rate | LogRank.TangentRun.conditional | passed | passed |

The [block proof](LogRank/TangentRun/README.md) uses
[Search](LogRank/TangentCoarse/Spec.lean).

| Equivalence and scalar rates | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Literal entries and minimum communication | LogRank.TangentAudit.equivalence, LogRank.TangentAudit.zero_one | passed | passed |
| Comparison of the two general rates | LogRank.TangentAudit.stronger, LogRank.TangentAudit.improvement | passed | passed |
| Gap to fixed powers of log rank | LogRank.TangentAudit.polylog | passed | passed |

| Partial transpose, analytic step | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Boundary derivative and quadratic penalty | LogRank.PPTStrip.boundary_deriv, LogRank.PPTStrip.estimate | passed | passed |
| Finite spectral calculus | LogRank.PPT.State.analytic, LogRank.PPT.State.inverse | passed | passed |
| Energy at zero and its derivative | LogRank.PPT.Square.Data.zero, LogRank.PPT.Square.Data.derivative | passed | passed |
| Opposite isometries | LogRank.PPT.Square.Data.forward_iso, LogRank.PPT.Square.Data.backward_iso | passed | passed |
| Both index orderings and their errors | LogRank.PPT.Square.Data.left_error, LogRank.PPT.Square.Data.right_error | passed | passed |
| Gram spectra and mixtures | LogRank.PPT.State.gram_entropy, LogRank.PPT.entropy_mix | passed | passed |
| Holevo bounds | LogRank.PPT.holevo_nn, LogRank.PPT.holevo_le, LogRank.PPT.holevo_le_entropy | passed | passed |
| Entropy increase for channels | LogRank.PPT.entropy_push | passed | passed |
| Single-test comparison | LogRank.PPT.Square.Data.compare | passed | passed |

See the [matrix estimate](LogRank/PPTSquare/README.md) for the input
hypotheses. This verifies one step toward the coupling.

| Test construction | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Pointwise optimization and simultaneous preparation | LogRank.TangentOptimize.optimize | passed | passed |
| Construction from arity and optimization | LogRank.TangentCoarse.search_from | passed | passed |
| Reduction to two arity conclusions | LogRank.TangentRun.of_arity | passed | passed |

| Probability tables and tests | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Four-channel entropy gap | LogRank.PPT.Reflection.Data.nonneg | passed | passed |
| Reflected test comparison | LogRank.PPT.Reflection.Data.certificate, LogRank.PPT.Reflection.Data.bound | passed | passed |
| Information in label blocks | LogRank.PPT.Measure.information | passed | passed |
| Symmetric table for an exponent on the boundary | LogRank.PPT.Block.Good.feasible | passed | passed |
| Simultaneous minimax choice | LogRank.PPT.Dual.simultaneous, LogRank.PPT.Table.choose | passed | passed |

The arity pair is the input to this reduction. For the coupling,
the table must work for every second encoder simultaneously.

| Arity argument | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Deficit recurrence and growth contradiction | LogRank.TangentArity.Scope.step, LogRank.TangentArity.signal_failure | passed | passed |
| Symmetric tensor estimate | LogRank.TangentArity.Transport.symmetric_bound | passed | passed |
| Simultaneous preparation of cuts | LogRank.TangentArity.Cut.prepare | passed | passed |
| All numerical thresholds | LogRank.TangentArity.Cut.cut_budget, LogRank.TangentArity.Cut.choices | passed | passed |
| Selection of a small first factor | LogRank.TangentArity.small_of_inverse, LogRank.TangentArity.pair_of_inverse | passed | passed |

| Positivity and limits | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Physical measurement gives a bounded test | LogRank.PPT.Measurement.test, LogRank.PPT.Test.score_le | passed | passed |
| Initial label state with arbitrarily small cost | LogRank.PPT.Block.start | passed | passed |
| Removing positivity and excess cost | LogRank.PPT.limit_universal | passed | passed |
| Universal estimate implies product and coupling bounds | LogRank.PPT.product_of_universal, LogRank.PPT.coupling_of_product | passed | passed |

The numerical schedule controls the costs used in the product alternative.

| Reduction to fixed-anchor grouping | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Symmetrization fixes copies | LogRank.TangentArity.Cut.projection | passed | passed |
| Phases, simultaneous tests and exceptional cost | LogRank.TangentArity.Cut.expansion, LogRank.TangentArity.Cut.Budget.typical_tests, LogRank.TangentArity.Cut.Room.moment_error | passed | passed |
| Both inverse conclusions given grouping | LogRank.TangentArity.inverse_of_grouping | passed | passed |
| Communication and rectangles given grouping | LogRank.TangentRun.of_grouping | passed | passed |

| Partial-transpose tests | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Entropy increment and measured comparison | LogRank.PPT.Block.append_statement | passed | passed |
| Universal symmetric table for all second encoders | LogRank.PPT.universal | passed | passed |
| Product of Holevo informations and draft bound | LogRank.PPT.product_bound, LogRank.PPT.coupling | passed | passed |
| Deterministic one-way communication in both directions | LogRank.PPT.simulation, LogRank.PPT.one_way | passed | passed |
| Equality lower bound and matching construction | LogRank.PPT.equality, LogRank.PPT.equality_matching | passed | passed |

The quantum-message results have no remaining proof obligations.
The first table in this pair records implications using the fixed-anchor estimate.

| Unrestricted communication bound | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Fixed-anchor grouping | LogRank.TangentArity.Cut.grouping | passed | passed |
| Inverse theorem and terminal-increment form | LogRank.TangentArity.inverse, LogRank.TangentArity.inverse_matrix | passed | passed |
| Reusable test with uniform constants | LogRank.TangentCoarse.search | passed | passed |
| Protocol and joint-law rectangle | LogRank.tangent_bound | passed | passed |
| Literal matrices and minimum-depth protocols | LogRank.tangent_literal, LogRank.tangent_zero_one | passed | passed |
| Public decoder and fixed transcript partition | LogRank.TangentAudit.Transcripts.direct, LogRank.TangentAudit.Transcripts.equivalence | passed | passed |
| Unshifted bound at rank ≥ 2 | LogRank.tangent_large_rank | passed | passed |
| Strict asymptotic improvement | LogRank.tangent_improvement | passed | passed |
| Groups and restrictions of product tables | LogRank.tangent_groups, LogRank.tangent_products | passed | passed |

The theorem gives exp(C log(2+r)^(1−c)) for absolute C > 0 and 0 < c < 1.
It has no assumptions on the input other than the finite domains and
the two-valued real encoding.

| Core statements and quantum extensions | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Seven core statements from Challenge | LogRank.challenge | passed | passed |
| Directional and first-order bounds | LogRank.PPT.directional_universal, LogRank.PPT.linear_universal | passed | passed |
| Strong subadditivity and simultaneous reflection | LogRank.PPT.Mirror.nonneg, LogRank.PPT.Mirror.reflection | passed | passed |
| Flag identities for both settings | LogRank.PPT.Flags.attainable, LogRank.PPT.Sites.attainable | passed | passed |
| Qualitative limit for separate exchangeability | LogRank.PPT.Site.limit, LogRank.PPT.Sites.limit_any | passed | passed |
| One symmetric extension and a common separable approximation | LogRank.PPT.Bi.approximation, LogRank.PPT.Bi.measurement | passed | passed |

| Multiple extensions and packing | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| One length choice for all tests | LogRank.PPT.Counts.select_lengths | passed | passed |
| Probability and centered test versions | LogRank.PPT.Multi.measurement, LogRank.PPT.Multi.approximation | passed | passed |
| Uniform trace-norm convergence with exact marginals | LogRank.PPT.Sites.uniform_exact | passed | passed |
| Single submission and explicit resources | LogRank.PPT.Verifier.single_proof, LogRank.PPT.Verifier.qubits | passed | passed |
| Packing and interpolation criteria | LogRank.PPT.Packing.packing, LogRank.PPT.Packing.rank_protocol | passed | passed |
| XOR under bounded multiplicity | LogRank.PPT.Packing.xor_bound | passed | passed |

| Sign rows and acceptance-only counterexamples | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Directional projective packing | LogRank.PPT.Cubic.packing | passed | passed |
| Centered fourth moment and communication | LogRank.PPT.Cubic.communication | passed | passed |
| Exact variance criterion and fixed parity queries | LogRank.PPT.Cubic.walsh_variance, LogRank.PPT.Cubic.xor_bound | passed | passed |
| Separable acceptance on symmetric extensions | LogRank.PPT.Wedge.counterexample, LogRank.PPT.Wedge.two_sided, LogRank.PPT.Wedge.one_sided | passed | passed |
| Tensor multiplication and amplification | LogRank.PPT.Wedge.hSep_paired, LogRank.PPT.Wedge.amplification | passed | passed |
| Failed approximation and transposed rejection | LogRank.PPT.Wedge.no_logarithmic_bound, LogRank.PPT.Wedge.rejection | passed | passed |

| Entropy quotients and noisy sums | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Entropic projection in exponent two | LogRank.Marton.project | passed | passed |
| Averaged variational charge | LogRank.Park.Family.charge | passed | passed |
| Four inputs and interaction ratio growth | LogRank.Park.Family.post_doubling, LogRank.Park.Family.growth | passed | passed |
| Rigidity with constant 149 | LogRank.Park.Family.rigidity, LogRank.Park.rigidity | passed | passed |
| Dimension-free exponential quotients | LogRank.Park.Family.exponential, LogRank.Park.exponential | passed | passed |
| Universal loss with simultaneous witness | LogRank.Park.contraction | passed | passed |
| Conditional resampling and coupled inputs | LogRank.Park.two_conditional, LogRank.Park.two_marks_support | passed | passed |
| Explicit small-subgroup estimates | LogRank.Park.one_small, LogRank.Park.two_small | passed | passed |

| Weighted binary addition | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Fixed-sum divergence and weighted pair theorem | LogRank.Park.fixed_sum, LogRank.Park.weighted | passed | passed |
| Full support, stationarity and defect | LogRank.Dyadic.exists_minimum, LogRank.Dyadic.Minimum.stationary, LogRank.Dyadic.Minimum.pointwise | passed | passed |
| Affine restriction and spectral floor | LogRank.Dyadic.restrict_explicit, LogRank.Dyadic.spectrum_floor | passed | passed |
| Full fibers and zero-sum remainder | LogRank.Dyadic.Regular.full_fiber, LogRank.Dyadic.Regular.zero_fiber | passed | passed |
| Exact signed square and truncation | LogRank.Dyadic.signed_square, LogRank.Dyadic.signed_truncation | passed | passed |
| All estimates on one restriction | LogRank.Dyadic.dyadic_walk | passed | passed |
| Bias and the square-root parameter | LogRank.Dyadic.bias, LogRank.Dyadic.SignedEstimates.alternative | passed | passed |

| Many inputs and exact constancy | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| All ordered tuples with prescribed sum | LogRank.Park.Many.bound, LogRank.Park.Many.zero_bound | passed | passed |
| Weighted centered moments | LogRank.Dyadic.Moments.amplified, LogRank.Dyadic.Moments.even_lower | passed | passed |
| Inverse normalizer and exact constancy | LogRank.Dyadic.Moments.inverse_normalizer, LogRank.Dyadic.Moments.constant | passed | passed |
| Crossed-kernel comparisons | LogRank.Dyadic.signed_obstruction_scale, LogRank.Dyadic.signed_cnd_scale | passed | passed |
| Negative type and binary cuts | LogRank.Dyadic.negative_iff_cut | passed | passed |
| Exact constancy under additional tests | LogRank.Dyadic.Moments.tests_constant, LogRank.Dyadic.Moments.negative_constant | passed | passed |
| Constant-coset reduction | LogRank.DyadicTree.parity, LogRank.DyadicTree.reduction | passed | passed |
| Conditional square-root logarithmic bound | LogRank.Dyadic.Moments.parity_of_crossing, LogRank.Dyadic.Moments.parity_of_negative | passed | passed |

| Dyadic obstructions | Lean declaration | Lake build | Fresh replay |
| --- | --- | --- | --- |
| Four-point law at every scale count | LogRank.Dyadic.Example.counterexample | passed | passed |
| Quantitative comparison after clipping | LogRank.Dyadic.signed_price_loss, LogRank.Dyadic.signed_active, LogRank.Dyadic.signed_approx | passed | passed |
| Sparse operator bound on the full output | LogRank.Dyadic.Gram.sparse_gram | passed | passed |
| Incompatible pairings on four distinct letters | LogRank.Dyadic.Rectangle.diss_obstruction, LogRank.Dyadic.Rectangle.no_second | passed | passed |
| Opposite signs on retained lists | LogRank.Dyadic.Rectangle.opposite_eq, LogRank.Dyadic.Rectangle.dyadic_rectangles | passed | passed |
| Simultaneous lower bounds on one restriction | LogRank.Dyadic.necessary, LogRank.Dyadic.restricted_obstruction | passed | passed |

The default build passed with 14,176 Lake jobs. Each result printed by Solution
depends only on a subset of `propext`, `Classical.choice`, `Quot.sound` in the output of
`#print axioms`. The main theorems use all three.
The project-wide Lean audit inspected 41,480 local declarations
including 31,466 theorems and generated theorem declarations. All passed.
The proof import graph has zero `sorry`, zero custom axioms and zero
`native_decide`. The command
`LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Solution` exited with
status 0 after replaying the integrated proof and its imports in an empty
environment. The build and replay use Lean's kernel.

The toolchain is Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
Mathlib v4.36.0 is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The rank-only subpower theorem covers every finite group. Obtaining
the stronger 2/3 exponent for all finite groups by the structural
argument still requires a universal simple-group hypothesis. This
project leaves the polylogarithmic Log-Rank Conjecture open.
