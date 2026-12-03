# Leak audit: square-root degree problem packet

## What the solver sees, item by item

**1. Form of P: "there is a real constant $C$ such that … $\le C\sqrt{\deg(f)}$"**
This is the standard form of the open question, $\sum_i \widehat f(\{i\}) = O(\sqrt{\deg f})$, as it appears in the problem-list and survey literature. The constant-1 form would arguably be the more unusual choice. The reason for the change (stopping a single small counterexample from settling not-P) is recorded only in the notes, and nothing in the statement hints at it. The existential form makes refutation harder and does not tilt toward either answer. Allowing $C$ to be any real, not just positive, is equivalent and neutral. **No leak.**

**2. "Decide whether $P$ holds: prove $P$ or prove not-$P$" and the order `answer_P` then `answer_notP`**
Both sides get symmetric template wording. The true side comes second, which is the default template order and carries no emphasis. **No leak.**

**3. Signed sum `singletonSum` rather than an absolute sum**
The signed sum is the classical phrasing, and the two universal forms are equivalent. The declaration name only describes the quantity. The names that would reveal the answer (`SignedViolations`, `AbsoluteRatios`, `Nonconstant`, `absoluteSingletonSum`) were removed. **No leak.**

**4. Edge-case clauses: "Let $n \ge 0$", "(with $\deg(f)=0$ if there is no such $S$)", "constants have degree $0$"**
These are routine junk-value conventions that match the Lean definitions. They point at no witness or construction. **No leak.**

**5. "$X$ uniform on the sign cube", "multilinear polynomial" background**
This is textbook notation. $X$ also appears in the paper's $E[f(X)H]$, but it is universal notation. Nothing hints at $H=\sum X_i$, conditional expectations, observations or readouts, Gaussian limits, or the tagged reporting rule. **No leak.**

**6. Attribution**
Gopalan and Servedio are not named, and there are no dates, "recently", "open", or "conjectured". The omission does not suggest a direction. **No leak.**

**7. Lean definitions copied verbatim from the official source**
These are `Cube`, `average`, `character`, the `by classical; exact` style, and `Problem.sign` with `false ↦ +1`. In principle this is a stylistic fingerprint of the source project. However, the solver has no web access and no copy of that file, and the definitions are generic. **Negligible; no action needed.**

**8. Hints about method, constants or witness size**
There are none. The statement mentions no majority benchmark, no $\sqrt{2/\pi}$, no $m$, $R$ or $h$, and nothing about block composition, amplification, or the size of any witness.

## Out of scope, but worth flagging

The notes say the new P and the `answer_notP` derivation "are to be compiled on the public Actions sandbox." That derivation is answer-aware: it shows which side is correct and the route through `SignedViolations`. Pushing it to a public CI service publishes it, and it may be cached or indexed. The solver is sandboxed, so this does not affect this packet. It is a leak risk for the problem more generally, so confirm it is intended before anyone runs it.

VERDICT: not-leaky

**Minimal edits:** none required.
