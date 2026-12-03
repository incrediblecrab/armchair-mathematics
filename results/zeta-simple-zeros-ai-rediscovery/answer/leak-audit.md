# Leak audit: zeta simple-on-critical-line packet

## Findings

**1. Definition bodies are verbatim from the source repository (main residual risk, weak to moderate).**
The notes confirm that every definition body is byte-identical to `Challenge.lean` after renaming. So is the property's body:
`∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T`.
Other distinctive fragments are `(analyticOrderAt riemannZeta ρ).toNat`, `∑ᶠ ρ ∈ …, zetaZeroOrder ρ`, and `(… ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zetaZeroOrder ρ = 1}).ncard`.
- A solver that saw the repository or paper (arXiv 2608.13637, Aug 2026) during training could recognise it, recall "two thirds", and possibly recall the method and authors.
- The renaming and the switch to a one-argument count help, but the shapes are unchanged. The ε/T₀ cumulative form with `(c - ε) * N ≤ N₀` is the single most recognisable line.
- This is a risk of (1), (2), (3) and (4) together, but it depends entirely on the solver's training data.

**2. The notation `N_0^{s}(T)` (weak).**
This matches the official `N0simple` and the notation the notes use (N₀ˢ). The classical Levinson–Conrey literature usually writes N₀*(T) or uses κ* for the simple proportion. It is a small recognition cue for (4).

**3. "simple and on the critical line" as the target (weak, mostly unavoidable).**
The question echoes the paper's title, "…are simple and on the critical line". The quantity itself is classical (Conrey's 2/5 is already a simple-zero result), so this cannot be removed without changing the problem. On its own it reveals nothing.

**4. "do not assume the Riemann Hypothesis" (very weak).**
Naming RH specifically primes the RH-conditional pair-correlation route (Montgomery: 2/3 simple under RH). That route is where the answer's constant lives and is close to the method. Still, "unconditional, no RH" is the natural way to phrase the requirement. Negligible.

**5. Background lists only on-line records (no leak, slight oddity).**
"more than five twelfths (… 2020)" is the latest result given, and the simple-zero records (Conrey 1989 simple, Bui–Conrey–Young 2011, Feng 2012) are left out. If anything this anchors the solver low (≤ 5/12). It does not hint at direction, at a recent result, or at the constant. The sentence "it is at most the on-line proportion" is neutral.

**Checked and clean:**
- "for as large a constant κ as you can" is open-ended, with no target, side or direction.
- "explicit real number" is neutral; the "rational or decimal" hint is already gone.
- Monotonicity, κ ≤ 0 triviality and the junk-value remarks are neutral.
- `SimpleCriticalLowerDensityAtLeast`, `zeroCount` and `answer` are neutral names.
- The template at κ = 0 is fine.
- Citations (Levinson 1974, Conrey 1989, Pratt–Robles–Zaharescu–Zeindler 2020) are correct as far as I know.
- Nothing hints at Gram matrices, the explicit formula, rank/trace or Frobenius ideas, 2/3, 0.6725, or Alpöge–Furman.

**Answer-notes housekeeping (not leaks, but the judge relies on these notes):**
- The rename table says `zerosIn → nontrivialZerosIn`, but `formal.lean` uses `nontrivialZerosUpTo`.
- The "Exactness" paragraph still writes `zeroCount 0 T` (two arguments).
- "Doubtful identifiers" says `open scoped BigOperators ComplexConjugate` is "kept verbatim", but the December 2 edit removed it.
- The notes state that nothing was compiled. The one-argument rewrite means the exactness claim (official ⇒ packet at κ = 2/3) should be checked by actually unfolding it in Lean.

## VERDICT: minor

## Minimal edits

1. **Break the verbatim shape of the formal statement** while keeping it equivalent:
   - State the property as `∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * zeroCount T ≤ simpleCriticalZeroCount T`, or use `Filter.liminf … ≥ κ` with a boundedness side condition.
   - Define the numerator with a single set-builder instead of the triple intersection, for example `{ρ | IsNontrivialZero ρ ∧ ρ.re = 1/2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard`. This also drops the `.toNat` detour for the simplicity test.
   - Optionally reorder the conjuncts in `nontrivialZerosUpTo`.
   - Re-verify in Lean that the official theorem implies the new property at 2/3, and update the notes.
2. **Rename `N_0^{s}(T)` to `N_0^{*}(T)`** (classical notation) in the statement, and rename `simpleCriticalZeroCount` accordingly if desired.
3. **Optionally** change "do not assume the Riemann Hypothesis or any other unproved statement" to "do not assume any unproved conjecture".
4. **In the notes only:** fix the rename table (`nontrivialZerosUpTo`), the `zeroCount 0 T` references and the stale `open scoped` remark. Keep the packet under a neutral path, not `zeta23`.
