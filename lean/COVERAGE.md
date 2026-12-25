# Lean coverage of the KAM Wiener trilogy

Generated from the English TeX inputs and the reviewed correspondence file.
The index includes every theorem, proposition, lemma and corollary environment,
including the unlabelled proposition. A separate source index lists sections
with arguments outside these environments. Remarks are included there.

A **partial** row names proved steps, possibly conditional. An **open** row
has no mapped proof yet. A **proved** row requires a matching statement with
all requested hypotheses discharged. The machine check confirms that the
references exist as kernel theorems. Equivalence with the paper requires review.

| Paper | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|
| I | 0 | 9 | 3 | 12 |
| II | 0 | 4 | 7 | 11 |
| III | 0 | 1 | 7 | 8 |

## Paper I

| Statement | Status | Checked declaration names | Scope and remaining work |
|---|---|---|---|
| [Theorem thm:coeff](../I/modular/introduction.tex#L60) · Coefficient threshold and tails | partial | &#96;KAM.I.Coeff.solve_marked_Jacobi&#96;<br>&#96;KAM.I.Coeff.Packet.positiveTreeSum_ge_star&#96;<br>&#96;KAM.I.Coeff.kernelWeight_multiple&#96;<br>&#96;KAM.I.Grid.star_bound&#96; | Identify the assembled tree sum with the full coefficient and prove the operator bounds, compactness and uniform sharpness. |
| [Theorem thm:radius](../I/modular/introduction.tex#L93) · Taylor error at each radius | partial | &#96;KAM.I.LiftSolution.unique&#96;<br>&#96;KAM.I.existence_of_shells&#96;<br>&#96;KAM.I.Envelope.Weight.split&#96;<br>&#96;KAM.I.Grid.radius_estimates&#96;<br>&#96;KAM.I.Envelope.Weight.D_zero_iff&#96; | Uniqueness and arithmetic splitting hold. Construct the exact shell solutions, supply the analytic tests and prove compact-direction estimates. |
| [Theorem thm:best](../I/modular/introduction.tex#L129) · Best polynomial error | partial | &#96;KAM.I.Grid.DegreeLE.mixed_eq_zero&#96;<br>&#96;KAM.I.Grid.minimax&#96;<br>&#96;KAM.I.Grid.ray_uniform&#96; | The finite-difference argument allows arbitrary polynomial competitors. Supply the response estimates for the upper approximant and the real grid. |
| [Lemma lem:kernel](../I/modular/coefficients.tex#L101) · Uniform marked coefficient bound | partial | &#96;KAM.I.Coeff.jacobi_factorization&#96;<br>&#96;KAM.I.Coeff.marked_momentum_lower&#96;<br>&#96;KAM.I.Coeff.derivative_exponent_room&#96; | Bound every factor of the marked recursion, including the resonant and mean terms. |
| [Lemma lem:strip](../I/modular/iteration.tex#L23) · Strip inverse and derivative bounds | partial | &#96;KAM.I.Strip.Mem.inverse_bound&#96;<br>&#96;KAM.I.Strip.Mem.refined_inverse&#96;<br>&#96;KAM.I.Strip.Mem.derivative&#96; | The Wiener estimates require a separate passage from a strip supremum and the arithmetic spacing estimate. |
| [Lemma lem:step](../I/modular/iteration.tex#L71) · One correction | partial | &#96;KAM.I.Flux.compatible_of_mean_zero&#96;<br>&#96;KAM.I.Flux.real_step&#96;<br>&#96;KAM.I.Flux.weighted_defects&#96; | Complete the analytic derivative, strip and increment estimates. |
| [Proposition prop:shells](../I/modular/iteration.tex#L214) · Existence and shell estimates | partial | &#96;KAM.I.Flux.newton_limit&#96;<br>&#96;KAM.I.existence_of_shells&#96; | Construct the iterates, prove uniform positivity and the holomorphic parameter estimates on each finite prefix. |
| [Lemma lem:partition](../I/modular/localization.tex#L37) · Three index sets | open | — | Prove the small-divisor separation estimates for the three classes. |
| [Proposition prop:wave](../I/modular/localization.tex#L79) · Response to one wave | open | — | Prove the two localized inversions including their zero-mode corrections. |
| [Corollary cor:rates](../I/modular/radius.tex#L191) · All fractional rates | partial | &#96;KAM.I.Envelope.Weight.response_bigO&#96;<br>&#96;KAM.I.Envelope.Weight.response_littleO&#96;<br>&#96;KAM.I.Envelope.Weight.no_next_littleO&#96; | The rate implications are proved for a response comparable to the claimed envelope. Instantiate the comparison for the nonlinear response. |
| [Proposition prop:jet](../I/modular/radius.tex#L209) · Necessity for any jet | open | — | Construct the inverse test curves and identify the jet on a dense domain. |
| [Proposition prop:saturation](../I/modular/examples.tex#L21) · Saturation at the exponent A+2 | partial | &#96;KAM.I.Coeff.chord_power_le&#96;<br>&#96;KAM.I.Coeff.divisor_multiple_le&#96; | Complete both inequalities using the continued fraction blocks. |

## Paper II

| Statement | Status | Checked declaration names | Scope and remaining work |
|---|---|---|---|
| [Theorem th:uniform](../II/modular/introduction.tex#L86) · Uniform leading term | partial | &#96;KAM.II.Recovery.sandwich&#96;<br>&#96;KAM.II.Recovery.pair_le&#96;<br>&#96;KAM.II.Recovery.J_eq_inf_risk&#96; | Prove the uniform linearization, tail estimates and finite column reduction. |
| [Theorem th:proj](../II/modular/introduction.tex#L130) · One residue class | open | — | Estimate the retained residue class and its error uniformly. |
| [Theorem th:gcd](../II/modular/introduction.tex#L151) · Arithmetic bounds | open | — | Prove the singleton and unrestricted amplitude estimates and reduce to convergents. |
| [Theorem th:class](../II/modular/introduction.tex#L175) · The linear law on a class | partial | &#96;KAM.II.ClassTest.cross_iff&#96;<br>&#96;KAM.II.ClassTest.threshold&#96;<br>&#96;KAM.II.ClassTest.strict_witness&#96; | The exponent calculation includes the exact threshold at type two. Supply the recovery implication and the counterexample rotation. |
| [Lemma lem:newton](../II/modular/lifts.tex#L69) · Newton estimate | partial | &#96;KAM.I.Flux.real_step&#96;<br>&#96;KAM.I.Strip.Mem.diophantine&#96; | Prove the precise differentiated and high-weight estimates for Paper II. |
| [Proposition prop:prefix](../II/modular/lifts.tex#L162) · Normalized solution and prefixes | partial | &#96;KAM.I.LiftSolution.unique&#96;<br>&#96;KAM.I.existence_of_shells&#96; | Construct the required prefixes with all uniform constants. |
| [Lemma lem:packet](../II/modular/packets.tex#L46) · Progression bound | open | — | Prove the oscillatory packet estimate. |
| [Lemma lem:transfer](../II/modular/packets.tex#L94) · Transfer to residue classes | open | — | Compare the original and projected columns. |
| [Theorem th:fixed](../II/modular/tests.tex#L76) · Test for a fixed rotation | open | — | Prove the necessity, sufficiency and subcases of the individual test. |
| [Theorem th:effective](../II/modular/effective.tex#L12) · Finite evaluation | open | — | Prove truncation, sampling and discretization estimates. |
| [Proposition prop:cont](../II/modular/effective.tex#L303) · Continuity and tails | open | — | Prove the equivalences, including the uniform endpoint and the image compactness condition. |

## Paper III

| Statement | Status | Checked declaration names | Scope and remaining work |
|---|---|---|---|
| [Theorem thm:paper-main](../III/modular/introduction.tex#L86) · All cutoffs for the sparse pairs | partial | &#96;KAM.III.Ledger.Point.v_identity&#96;<br>&#96;KAM.III.Ledger.Certificate.bounds&#96; | The exponent ledger supports the drift estimates. The paired construction and the matching upper and lower recovery bounds remain to be proved. |
| [Theorem thm:cluster](../III/modular/introduction.tex#L141) · Leading constant and transition | open | — | Prove the upper bound, realization, variational formula and certified constants. |
| [Theorem thm:cubic](../III/modular/introduction.tex#L186) · Two histories | open | — | Construct both rotations, including the three-frequency example and its matching upper bound. |
| [Lemma lem:paper-central](../III/modular/reduction.tex#L194) · Central projection | open | — | Prove the projected estimates for the paired denominators. |
| [Proposition fast-reduction-1](../III/modular/fast-reduction.tex#L284) · Fast profiles and corrections | open | — | Prove the two-variable reduction with the stated errors. |
| [Lemma lem:positive-low-window](../III/modular/cell-correlations.tex#L57) · Positive window at low curvature | open | — | Prove positivity and the length bounds. |
| [Lemma lem:paper-rotation](../III/modular/rotation-and-variation.tex#L10) · Rotation estimates | open | — | Prove the difference estimates for the fast and slow functions. |
| [Lemma lem:paper-variation](../III/modular/rotation-and-variation.tex#L80) · Variation on physical intervals | open | — | Prove all variation and drift estimates. |

## Source index

Links in the third column point to section and subsection headings.
Equation counts include explicitly labelled equations.

| Paper | Source | Section lines | Statements | Labelled equations |
|---|---|---|---:|---:|
| I | [introduction](../I/modular/introduction.tex) | [1](../I/modular/introduction.tex#L1) · [14](../I/modular/introduction.tex#L14) · [54](../I/modular/introduction.tex#L54) | 3 | 8 |
| I | [context](../I/modular/context.tex) | [1](../I/modular/context.tex#L1) | 0 | 0 |
| I | [coefficients](../I/modular/coefficients.tex) | [1](../I/modular/coefficients.tex#L1) · [9](../I/modular/coefficients.tex#L9) · [70](../I/modular/coefficients.tex#L70) · [94](../I/modular/coefficients.tex#L94) · [173](../I/modular/coefficients.tex#L173) | 1 | 7 |
| I | [iteration](../I/modular/iteration.tex) | [1](../I/modular/iteration.tex#L1) · [10](../I/modular/iteration.tex#L10) · [59](../I/modular/iteration.tex#L59) · [173](../I/modular/iteration.tex#L173) · [206](../I/modular/iteration.tex#L206) | 3 | 12 |
| I | [localization](../I/modular/localization.tex) | [1](../I/modular/localization.tex#L1) | 2 | 5 |
| I | [radius](../I/modular/radius.tex) | [1](../I/modular/radius.tex#L1) · [8](../I/modular/radius.tex#L8) · [56](../I/modular/radius.tex#L56) · [133](../I/modular/radius.tex#L133) | 2 | 8 |
| I | [examples](../I/modular/examples.tex) | [1](../I/modular/examples.tex#L1) · [2](../I/modular/examples.tex#L2) · [71](../I/modular/examples.tex#L71) · [86](../I/modular/examples.tex#L86) · [109](../I/modular/examples.tex#L109) · [160](../I/modular/examples.tex#L160) | 1 | 4 |
| II | [introduction](../II/modular/introduction.tex) | [1](../II/modular/introduction.tex#L1) | 4 | 15 |
| II | [context](../II/modular/context.tex) | [1](../II/modular/context.tex#L1) | 0 | 0 |
| II | [lifts](../II/modular/lifts.tex) | [1](../II/modular/lifts.tex#L1) · [7](../II/modular/lifts.tex#L7) · [64](../II/modular/lifts.tex#L64) · [144](../II/modular/lifts.tex#L144) | 2 | 11 |
| II | [uniform](../II/modular/uniform.tex) | [1](../II/modular/uniform.tex#L1) · [7](../II/modular/uniform.tex#L7) · [60](../II/modular/uniform.tex#L60) · [78](../II/modular/uniform.tex#L78) · [116](../II/modular/uniform.tex#L116) | 0 | 13 |
| II | [packets](../II/modular/packets.tex) | [1](../II/modular/packets.tex#L1) · [8](../II/modular/packets.tex#L8) · [84](../II/modular/packets.tex#L84) | 2 | 8 |
| II | [arithmetic](../II/modular/arithmetic.tex) | [1](../II/modular/arithmetic.tex#L1) · [3](../II/modular/arithmetic.tex#L3) · [43](../II/modular/arithmetic.tex#L43) · [100](../II/modular/arithmetic.tex#L100) · [137](../II/modular/arithmetic.tex#L137) | 0 | 9 |
| II | [tests](../II/modular/tests.tex) | [1](../II/modular/tests.tex#L1) · [23](../II/modular/tests.tex#L23) · [73](../II/modular/tests.tex#L73) · [170](../II/modular/tests.tex#L170) | 1 | 5 |
| II | [effective](../II/modular/effective.tex) | [1](../II/modular/effective.tex#L1) · [27](../II/modular/effective.tex#L27) · [84](../II/modular/effective.tex#L84) · [134](../II/modular/effective.tex#L134) · [246](../II/modular/effective.tex#L246) · [293](../II/modular/effective.tex#L293) | 2 | 3 |
| III | [introduction](../III/modular/introduction.tex) | [1](../III/modular/introduction.tex#L1) · [58](../III/modular/introduction.tex#L58) · [111](../III/modular/introduction.tex#L111) · [177](../III/modular/introduction.tex#L177) · [210](../III/modular/introduction.tex#L210) | 3 | 15 |
| III | [background](../III/modular/background.tex) | [1](../III/modular/background.tex#L1) | 0 | 0 |
| III | [reduction](../III/modular/reduction.tex) | [1](../III/modular/reduction.tex#L1) · [3](../III/modular/reduction.tex#L3) · [60](../III/modular/reduction.tex#L60) · [138](../III/modular/reduction.tex#L138) · [219](../III/modular/reduction.tex#L219) | 1 | 15 |
| III | [fast-reduction](../III/modular/fast-reduction.tex) | [1](../III/modular/fast-reduction.tex#L1) · [38](../III/modular/fast-reduction.tex#L38) · [227](../III/modular/fast-reduction.tex#L227) | 1 | 10 |
| III | [cell-correlations](../III/modular/cell-correlations.tex) | [1](../III/modular/cell-correlations.tex#L1) · [25](../III/modular/cell-correlations.tex#L25) · [152](../III/modular/cell-correlations.tex#L152) · [168](../III/modular/cell-correlations.tex#L168) · [230](../III/modular/cell-correlations.tex#L230) | 1 | 8 |
| III | [rational-selection](../III/modular/rational-selection.tex) | [1](../III/modular/rational-selection.tex#L1) · [48](../III/modular/rational-selection.tex#L48) · [118](../III/modular/rational-selection.tex#L118) · [192](../III/modular/rational-selection.tex#L192) | 0 | 6 |
| III | [rotation-and-variation](../III/modular/rotation-and-variation.tex) | [1](../III/modular/rotation-and-variation.tex#L1) | 2 | 2 |
| III | [signed-cells](../III/modular/signed-cells.tex) | [1](../III/modular/signed-cells.tex#L1) · [29](../III/modular/signed-cells.tex#L29) · [99](../III/modular/signed-cells.tex#L99) · [152](../III/modular/signed-cells.tex#L152) · [207](../III/modular/signed-cells.tex#L207) | 0 | 8 |
| III | [exponent-ledger](../III/modular/exponent-ledger.tex) | [1](../III/modular/exponent-ledger.tex#L1) | 0 | 0 |
| III | [leading](../III/modular/leading.tex) | [1](../III/modular/leading.tex#L1) · [10](../III/modular/leading.tex#L10) · [84](../III/modular/leading.tex#L84) · [105](../III/modular/leading.tex#L105) · [198](../III/modular/leading.tex#L198) | 0 | 7 |
| III | [profile](../III/modular/profile.tex) | [1](../III/modular/profile.tex#L1) · [26](../III/modular/profile.tex#L26) · [61](../III/modular/profile.tex#L61) · [93](../III/modular/profile.tex#L93) | 0 | 5 |
| III | [transition](../III/modular/transition.tex) | [1](../III/modular/transition.tex#L1) · [26](../III/modular/transition.tex#L26) · [65](../III/modular/transition.tex#L65) · [141](../III/modular/transition.tex#L141) | 0 | 5 |
| III | [realization](../III/modular/realization.tex) | [1](../III/modular/realization.tex#L1) · [7](../III/modular/realization.tex#L7) · [41](../III/modular/realization.tex#L41) · [94](../III/modular/realization.tex#L94) · [142](../III/modular/realization.tex#L142) | 0 | 4 |
| III | [certificates](../III/modular/certificates.tex) | [1](../III/modular/certificates.tex#L1) · [22](../III/modular/certificates.tex#L22) · [98](../III/modular/certificates.tex#L98) | 0 | 2 |
| III | [history](../III/modular/history.tex) | [1](../III/modular/history.tex#L1) · [11](../III/modular/history.tex#L11) · [51](../III/modular/history.tex#L51) | 0 | 3 |
| III | [construction](../III/modular/construction.tex) | [1](../III/modular/construction.tex#L1) · [12](../III/modular/construction.tex#L12) · [61](../III/modular/construction.tex#L61) · [113](../III/modular/construction.tex#L113) · [168](../III/modular/construction.tex#L168) · [195](../III/modular/construction.tex#L195) · [248](../III/modular/construction.tex#L248) | 0 | 17 |
| III | [alignment](../III/modular/alignment.tex) | [1](../III/modular/alignment.tex#L1) · [3](../III/modular/alignment.tex#L3) · [61](../III/modular/alignment.tex#L61) · [169](../III/modular/alignment.tex#L169) | 0 | 7 |

Normalized SHA-256 of the listed source modules is `6b50e766fdb956cdb37a96e0fdc84cb9b25ba2d98bd222bdca49e2fb08a4adea`.
