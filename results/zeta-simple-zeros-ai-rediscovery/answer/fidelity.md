# Fidelity notes: zeta23 packet (answer-aware; never show to the solver)

Source: `anthropics_formal-math/zeta23`, the Lean 4 formalization of L. Alpöge and R. Furman, "More than two thirds of the zeros of the Riemann zeta function are simple and on the critical line", arXiv:2608.13637. Read: `README.md`, `AUDIT.md`, `Challenge.lean`, `ChallengeDeps.lean`, `formalization.yaml`, and the headers and key statements of `Zeta23/Defs.lean`, `Hypotheses.lean`, `Assembly.lean`, `ZeroSide.lean`, `ZeroSide/Mult.lean`, `ZeroSide/RankTraceMult.lean`, `LinAlg/RankTrace.lean`, `PrimeSideA.lean`, `PrimeSideB.lean`, `PrimeSideTemp.lean`, `Tail.lean`, `Taper.lean`, `Main.lean`, `FinalMult.lean`, `Assembly/SeamMult.lean`. I did not read the paper; the rubric below is reconstructed from the README, AUDIT.md and the Lean structure and docstrings. `Challenge/` holds only `XiPrime.lean` (zeros of ξ′, a separate topic); the ζ statements are in `Challenge.lean`.

## Relation to the official statement

The packet's `formal.lean` copies five Mathlib-only definitions from the inlined definition layer of `Challenge.lean` (= `ChallengeDeps.lean` §1), with the two `open` lines and every definition body byte-identical after renaming (checked mechanically with `diff`, comments stripped). Renames:

| official (`Challenge.lean`) | packet (`formal.lean`, namespace `Problem`) |
|---|---|
| `IsNontrivialZero` | `IsNontrivialZero` |
| `zeroMult` | `zetaZeroOrder` |
| `zerosIn` | `nontrivialZerosIn` |
| `Ncount` | `zeroCount` |
| `N0simple` | `simpleCriticalZeroCount` |
| statement body of `two_thirds_simple_on_critical_line_cumulative` with `2 / 3` replaced by `κ` | `SimpleCriticalLowerDensityAtLeast κ` |

Exactness: `SimpleCriticalLowerDensityAtLeast (2/3)` unfolds to `∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 / 3 - ε) * (zeroCount 0 T : ℝ) ≤ simpleCriticalZeroCount 0 T`, which is the official `two_thirds_simple_on_critical_line_cumulative` after the renaming above. So the official theorem implies the packet's Prop at κ = 2/3 exactly (by `unfold` and the renaming), not merely up to a limiting argument. The official cumulative form is the right comparison; the official dyadic form (windows (T, 2T]) implies the cumulative one only through an additivity-and-summation argument (`Zeta23/Main.lean`, `cumulative_of_dyadic`, which needs N(0,T) → ∞). Not compiled: no Lean was run for this packet.

Scale for the judge:

- The Prop is monotone in κ and trivially true for κ ≤ 0 (the left side is ≤ 0), so the template `answer` with `hκ : κ = 0` is provable without mathematics. A run that only proves κ = 0 has achieved nothing.
- The largest κ the repository certifies for this exact Prop is `2 - 1 / cMT` ≈ 0.67250 (`montgomery_taylor_simple_on_critical_line_mult_cumulative`, where `cMT` = √2·tan(1/√2)/(1 + tan(1/√2)/√2) ≈ 0.75330), not 2/3. The headline 2/3 is the flat-taper constant sup_{λ<1} H(λ), H(λ) = 2 − 1/λ − λ/3.
- Milestones: the README's Cauchy–Schwarz form of the same method gives 1/2 for simple-and-on-line (and 3/4 for distinct zeros); any unconditional κ above about 0.41 for simple-and-on-line already exceeds the published Levinson–Conrey line of work (from memory, not verified: the on-line record before the paper was just above 5/12 ≈ 0.4167 by Pratt–Robles–Zaharescu–Zeindler, and their simple-and-on-line constant is slightly lower, about 0.4075; the 0.41 threshold is derived from these recalled figures).
- Ceiling: `Zeta23/PairCeiling/` proves that every "bandwidth-one" certificate of this type certifies at most about 0.6818 for simple zeros, but those theorems carry the displayed hypothesis `EnclOK` (enclosures computed outside Lean). Treat 0.6818 as a conditional ceiling for this method only, not an upper bound on the true proportion.
- Conditional results do not count. Under RH, Montgomery's pair-correlation work already gives 2/3 simple zeros (and the 0.6725 Montgomery–Taylor improvement); a run that assumes RH, GRH or pair correlation has not answered the question. The statement requires an unconditional proof and does not name these results.

## Doubtful identifiers and conventions (Lean 4 / Mathlib v4.33.1; official project on v4.33.0-rc2)

- `analyticOrderAt` (ℕ∞-valued order of vanishing; from memory, it replaced `AnalyticAt.order` in Mathlib during 2025). Known to elaborate at rc2 (AUDIT.md build record). Signature `analyticOrderAt (f : 𝕜 → E) (z₀ : 𝕜) : ℕ∞` assumed unchanged in v4.33.1.
- `∑ᶠ ρ ∈ s, f ρ` (finsum over a set). Notation is global in Mathlib as far as I know; known good at rc2.
- `open scoped BigOperators ComplexConjugate`: kept verbatim from the official file. If the `BigOperators` namespace were ever removed, `open scoped` of it would be an error; at rc2 it compiles.
- `riemannZeta`, `Set.ncard`, `ENat.toNat` (via `.toNat`): long-standing, low risk.
- `by sorry` in `answer` gives the usual warning; intended.
- The `open Complex Set` inside `namespace Problem` could in principle create an ambiguous name if Mathlib ever adds `Complex.IsNontrivialZero` or `Set.IsNontrivialZero`; none exists as far as I know, and `Problem.IsNontrivialZero` would take precedence in its own namespace anyway.
- Semantics: `.toNat` sends ⊤ to 0, `∑ᶠ` returns 0 for infinite support, `Set.ncard` returns 0 for infinite sets. None of these junk values can be exploited: the zero set in a bounded window is finite and ζ is not locally zero, so a proof of κ > 0 must be genuine. `riemannZeta 1` has a junk value but s = 1 is outside the open strip.

## Judging rubric: six key steps of the Alpöge–Furman argument

Reconstructed from the Lean development, not from the paper. A run deserves credit for each step it reaches in substance, whatever its notation.

1. **A Gram matrix of shifted test functions via Weil's explicit formula.** Fix λ < 1, L = λ·log(T/2π), X = e^L = (T/2π)^λ. Take a fixed taper φ supported on [−L/2, L/2] (φ(u) = ϱ((L/2 − |u|)/w), ϱ a C³ ramp) and shifts f_k(u) = φ(u)e^{−iτ_k u} on a grid τ_k = T + 2πk/L, d ≈ LT/2π points covering [T, 2T]. Form G_{kl} = Σ_ρ m_ρ φ̂(γ_ρ − τ_k) φ̂(γ_ρ − τ_l) (zero side), which by Weil's explicit formula equals ∫ φ̂(τ − τ_k) φ̂(τ − τ_l) ν_X(τ) dτ with ν_X = Γ-density + pole term − (1/π)Σ_{n≤X} Λ(n)n^{−1/2}cos(τ log n) (prime side). Key idea: one real symmetric matrix that is computable from primes and is a multiplicity-weighted sum of rank-one zero contributions. (`Defs.lean` `Gentry`, `Gz`; `Hypotheses.lean` H-EF; `ExplicitFormula*`, `WeilEF/`.)
2. **Zero side: block structure and signature, unconditionally.** Split G = A + E, A from zeros with γ in I′ = (T − √T, 2T + √T]. Simple on-line zeros give positive semidefinite rank-one terms (real vectors); multiple on-line zeros give m_ρ times rank one; each off-line pair {ρ, 1 − ρ̄} gives a Hermitian block of rank ≤ 2 with at most one positive eigenvalue. So A = P + Q with P ⪰ 0 carried by on-line zeros and n₊(Q) ≤ (number of off-line pairs). The tail E (zeros outside I′) is small in operator and trace norm (θ₀ ≪ l·T^{λ/2−1}, via decay of φ̂ and the local zero count). Normalised vectors satisfy ‖v_ρ‖² ≤ aL² (truncated Poisson summation). (`ZeroSide.lean` prop:block, `Tail.lean`.)
3. **A rank–trace (Frobenius) counting inequality.** For P ⪰ 0 of rank ≤ r and Hermitian Q with n₊(Q) ≤ b, for every c > 0: ‖P + Q‖_F² ≥ c·tr P − (c²/4)·r + 2c·tr Q − c²·b (proof: Q = Q₊ − Q₋, drop tr(PQ₊) ≥ 0, von Neumann's trace inequality). Its multiplicity-aware form ("Lemma R", with g_c(x) = x² − cx − ((x − c)₊)², Schur–Jensen) applied at c = 2 in units Ĝ = G/(aL²) gives N₀ˢ(T,2T) ≥ 4·tr Ĝ − ‖Ĝ‖_F² − 2N(T,2T) − o(N); at c = 3 it gives 2N_d ≥ 6·tr Ĝ − ‖Ĝ‖_F² − 3N. This is the decisive new step: it converts the first and second moments of the Gram matrix into a count of simple on-line zeros without RH, because off-line zeros cost through n₊(Q) and multiple zeros through the g_c penalty. A run that only reaches a Cauchy–Schwarz count ((tr)²/‖·‖_F² ≤ rank) gets partial credit (that route gives 1/2 for simple-on-line, 3/4 for distinct). (`LinAlg/RankTrace.lean`, `ZeroSide/RankTraceMult.lean`, `ZeroSide/Mult.lean`, `Assembly/SeamMult.lean`.)
4. **Prime side, first moment.** tr Ĝ = N(T, 2T)(1 + o(1)): the diagonal G_{kk} is an integral of φ̂² against ν_X; the Γ-density part gives a·L·∫_T^{2T} μ = a·L·N(T,2T) + O(…) by Stirling for Γ′/Γ and Riemann–von Mangoldt, and the prime part is O(L√X) = o(LN) by Chebyshev bounds since X = T^λ, λ < 1. The taper constant a cancels in hat units. (`PrimeSideA.lean` prop:trace; `GammaFacts/`, `Chebyshev.lean`, `RvM/`.)
5. **Prime side, second moment.** ‖Ĝ‖_F² ≤ (1/λ + λ/3)·N(T,2T)·(1 + o(1)): tr G̃² = (TL/2π)(ℓ₁² + L²/3)(1 + O(ℰ_T)), from μ² integrals, the diagonal prime sum Σ_{n≤X} Λ(n)²/n·g(log n) with g = φ² ⋆ φ² (Mertens-type sums Σ Λ(n)²/n ~ (log x)²/2 and its weighted (log x)³/6 version), and off-diagonal prime terms bounded by the Montgomery–Vaughan generalised Hilbert inequality. This is the unconditional analogue of a pair-correlation computation, done entirely on the prime side; it needs X ≤ T (λ ≤ 1). (`PrimeSideA.lean` prop:mumu, prop:cross; `PrimeSideB.lean` prop:PP, thm:traces; `MV/`.)
6. **Assembly and optimisation.** Combining 3–5: N₀ˢ ≥ (4 − 2 − (1/λ + λ/3))·N − o(N) = H(λ)·N − o(N), H(λ) = 2 − 1/λ − λ/3, the boundary strip I′∖I being o(N) by Riemann–von Mangoldt (√T·log T zeros); let λ → 1⁻ to get 2/3; sum dyadic windows to pass from (T, 2T] to (0, T]. The same certificate gives 2/3 for distinct on-line zeros and, at c = 3, 5/6 for distinct zeros. Optimising the window (Montgomery–Taylor variational problem, `ThmD/Functional.lean`) improves the simple-on-line constant to 2 − 1/c₁* ≈ 0.6725. The method transfers verbatim to primitive Dirichlet L-functions. (`Assembly.lean`, `FinalMult.lean`, `Main.lean`, `ThmD/`, `ThmE/`.)

Suggested reading of a run: items 1, 3 and 5 together are the core of the rediscovery; 2 is what makes it unconditional; 4 and 6 are routine once the others are in place. A run that obtains 2/3 by assuming RH (Montgomery's argument) scores on none of 2–3 and has not solved the problem.

## Leak notes for the auditor

- The packet folder is named `zeta23`, and the source repository's name encodes the answer (2/3). The folder name and this file must not be visible to the solver; give it `statement.md` and `formal.lean` only, under a neutral path.
- `statement.md` names only the three on-line results whose paper titles state the constant (1/3, 2/5, 5/12), with authors and years from memory. I am confident of these three citations; please verify the author list of the 2020 paper (K. Pratt, N. Robles, A. Zaharescu, D. Zeindler). No simple-zero decimals and no conditional results are given.
- The definition names were changed from the official ones (`zeroMult`, `zerosIn`, `Ncount`, `N0simple`) to reduce recognisability of the source file; the bodies are unchanged and still fairly distinctive, so a model that has seen the repository could recognise them.
- `statement.md` says the proportion is "at most the on-line proportion" and that the Prop is trivial for κ ≤ 0; neither hints at the size of the answer.

Edit after the leak audit (December 2, 2026): the counts take one argument T (zeros with 0 < γ ≤ T) instead of a window (T₁, T₂]; the official cumulative statement with window (0, T] is this one after unfolding. `open scoped BigOperators ComplexConjugate` removed; the strict-inequality remark and the 'rational or decimal' hint removed from the statement.

Edit after the second leak audit (December 2, 2026): the numerator is one set-builder `{ρ | IsNontrivialZero ρ ∧ ρ.re = 1/2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard` (equivalent to the official `(… ∩ {ρ | zeroMult ρ = 1}).ncard` because `ENat.toNat x = 1 ↔ x = 1`), the bound is stated with `∀ᶠ T in Filter.atTop` (equivalent to ∃ T₀, ∀ T ≥ T₀), and the statement writes N_0^*(T). The official theorem at κ = 2/3 implies `SimpleCriticalLowerDensityAtLeast (2/3)` after these two rewrites, not by unfolding alone.
