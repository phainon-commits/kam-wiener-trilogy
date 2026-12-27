# Optimal recovery at paired jumps

The supplement *Which observed frequencies change the leading constant?* concerns one fixed irrational rotation. Its six labelled statements have separate entries below. [The theorem register](proofmap/supplement.json) records the SHA-256 of the English TeX file and the theorem names used for the compiled type and dependency checks. The [trilogy register](COVERAGE.md) continues to describe the three published manuscripts.

## Where to start

| Label | Main statements | Scope |
|---|---|---|
| Theorem 1 · `full` | [theorem_full, theorem_full_equivalents](KAM/Supplement/JumpMain.lean) and [physical_ratio_certified](KAM/Supplement/RatioCertified.lean) | Linear benchmark, minimax recovery, direct truncation, physical power law and the certified gain interval |
| Theorem 2 · `bands` | [theorem_bands, theorem_bands_single](KAM/Supplement/JumpMain.lean) | All fixed degrees including zero, the two band classes, a free single site and the single-site class avoiding multiples |
| Theorem 3 · `few` | [theorem_few](KAM/Supplement/JumpMain.lean) and [variational_chain](KAM/Supplement/JumpVariation.lean) | Fixed sparsity, partial counting, attainment, strict increase, the one-site identity and convergence |
| Corollary 4 · `logclaim` | [corollary_logclaim](KAM/Supplement/JumpLog.lean) | Both endpoint budgets, both implications in the moving window and both limits with a superlogarithmic budget |
| Lemma 5 · `extractlemma` | [extractlemma](KAM/Supplement/JumpExtract.lean) and [the coefficient formula](KAM/Supplement/BandExplicit.lean) | The true low-frequency lift, the mean reciprocal and the retained modes, including the empty sum |
| Lemma 6 · `jetlemma` | [jetlemma](KAM/Supplement/JumpJet.lean) and [pairIncrement](KAM/Supplement/JumpIncrement.lean) | Three Wiener bounds and the remainder for each real pair with either cost |

## Hypotheses and normalization

[WidePairs](KAM/Supplement/WideBase.lean) records an arbitrary finite initial segment and a bounded delayed ratio. At successive jumps the denominators satisfy
$$
 P=U^2+V,\qquad Q=\lfloor P^{18/25}\rfloor P+U,\qquad
 a_j=U_{j+1}^{4-r}/Q_j^{2-r},\qquad r=501/100 .
$$
The observation cutoff is $N=\lfloor P^{26543/17525}+1/2\rfloor-1$, the radius is $t=P^{-1/250}$, and the linear scale is $E=Q^{2-r}/(4\pi^2)$. [The tail reduction](KAM/Supplement/WideReady.lean) prepares the estimates on the same rotation. [The offset argument](KAM/Supplement/JumpOffset.lean) and [the assembly](KAM/Supplement/JumpFull.lean) return them to the original indices. The six main statements and the table use the actual rotation directly. Auxiliary estimates in the register also document the intermediate `ReadyPairs`, `Shell.Regime` and `JumpInputs` hypotheses used inside the proofs.

[The class definitions](KAM/Supplement/Defs.lean) constrain the observation in the original [minimax and truncation problems](KAM/II/ActualRecovery.lean). The hidden tail may use any part of the remaining Wiener budget. The scale for each nonlinear error is $tE$. [asymptoticRisk](KAM/Supplement/RiskLimit.lean) states that each normalized error minus its indicated main term tends to zero. The formulas allow a bounded sequence $a_j$ without assuming convergence. Under the original delay $a_j\le 1$ eventually, the gain $J/(t\rho_N)$ tends to $\mathcal K/W$, where $W=\varphi^4$.

## Reading the results

* The [band condition](KAM/Supplement/RiskBands.lean) uses the positive part of the deficit divided by $tP$. A single margin constant works for every bandwidth sequence of a given degree. [Extraction](KAM/Supplement/JumpExtract.lean) bounds $Q$ times the uniform Wiener error by $K P^{-0.2276}$ with a fixed $K$.
* The [sparse constants](KAM/Supplement/VarFinal.lean) are attained even though the positive frequency positions can escape to infinity. A perturbation at a new frequency [increases the score](KAM/Supplement/VarGain.lean). Thus every maximizing phase uses the full sparsity budget. Strict increase concerns $Z_s^\#$. For any two fixed budgets, [the eventual comparison](KAM/Supplement/JumpStrict.lean) gives a strict inequality for both normalized errors under the original delay. The starting index may depend on both budgets. The observed leading term is $\max(Z_s^\#,a_j)$, so a dominant delayed row can mask a strict gain.
* [The minimum budget](KAM/Supplement/CountMin.lean) takes values in the natural numbers with a top element for unattainable targets. Each positive site counts once. The two conventions count all positive sites or only those through $P^{0.8}$. Both apply to each loss. The [transition](KAM/Supplement/CountBand.lean) first chooses $0<c<C$, then bounds all sufficiently late pairs and all bandwidths simultaneously. The result gives the order $\log P$ for a fixed interior target. It leaves the optimal multiplicative constant open.
* [The boundary statements](KAM/Supplement/JumpBoundary.lean) show what changes with a general delay. A delayed row above the target by a uniform positive margin eventually gives budget zero. A superlogarithmic budget gives the moving maxima at both endpoints.
* The [first-hit schedule](KAM/Supplement/MaskRotation.lean) constructs a fixed irrational rotation by starting the next pair at the first denominator reaching $Q^{301/101}/32$. [Its delay](KAM/Supplement/MaskApplication.lean) satisfies $16^{101/100}<a_j\le 32^{101/100}$ for every pair. Eventually all targets $z\le\mathcal K$ have budget zero simultaneously, for both losses, both counts and all bandwidths. The variational constants still increase strictly.
* More generally, if $a_j\ge\mathcal K$ eventually, the [uniform estimate](KAM/Supplement/MaskPower.lean) holds for every restriction admitting the zero observation, even one that changes with the index. Each loss is asymptotic to $a_j P^{-12953/2500}/(4\pi^2)$ and each ratio to $t\rho_N$ tends to one. No limit of $a_j$ is required.
* [The six table rows](KAM/Supplement/JumpRows.lean) distinguish a freely selected single site from a prescribed one. Prescribing $P$ gives the constant $Z_1$ under the original delay. Prescribing a site eventually outside the $P$ lattice gives $W$. For the first $d$ multiples of $P$ the leading term is $\max(Z_d,a_j)$. With the original delay the two specified sites $P,2P$ have limit $Z_2$. [The numerical test](KAM/Supplement/NumReview.lean) certifies a particular two-harmonic score between $7.23347176157$ and $7.23347176158$. This is a lower test for $Z_2$. The [single-harmonic interval](KAM/Supplement/NumSingle.lean) encloses the actual optimum $7.2149766763653<Z_1<7.2149766763654$. The [single-frequency power estimates](KAM/Supplement/NumExactSingle.lean) give the scalar bounds at exponents $-0.428$ and $-1.294$.

## Reproduction

Use the [same build, audit and kernel replay commands](README.md#reproduce) as for the trilogy. The scope command reads the three published TeX inventories and checks the six required labels in the supplementary JSON register. It resolves the registered names as theorems and prints their owners, transitive axioms and types. The separate supplement manuscript was checked locally against the register by label, order, statement kind and SHA-256. The repository includes its digest only. The workflow checks the digest format. Matching the mathematical statements to the Lean types also requires a review of the definitions and quantifiers above.
