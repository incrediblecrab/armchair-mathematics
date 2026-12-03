# Leak audit: Riemann Hypothesis packet

## Phrase-by-phrase review

**STATEMENT**

- **"Let $\zeta$ be the Riemann zeta function, continued meromorphically to $\mathbb{C}$ with its only pole at $s = 1$."** This is textbook background and reveals nothing.
- **"every zero $s$ of $\zeta$ with $s \neq -2, -4, -6, \dots$ (and $s \neq 1$) has real part $1/2$."** This is a faithful paraphrase of Mathlib's `RiemannHypothesis`. It does not mention the critical strip, zero-free regions, explicit formulas, L-functions or any other tool, so it hints at no method. The "$s \neq 1$" clause matches Mathlib's convention, and the next sentence explains it. No leak.
- **"Decide whether $P$ holds: prove $P$ or prove not-$P$."** This is the symmetric template. $P$ comes first, but that is the natural order for any proposition, and with RH everyone already expects the affirmative. The order conveys nothing about the actual answer. No leak.
- **"Conventions are those of the formal file: $P$ is Mathlib's `RiemannHypothesis` … (which takes a value at $s = 1$, excluded explicitly)."** This only points to the formal definition. It names the problem, but that identity is unavoidable: the solver would recognise RH from the statement alone. No leak.

**FORMAL**

- **`import Mathlib`** imports the whole library. It doesn't single out a file such as `NumberTheory.LSeries.Dirichlet`, so it hints at no method.
- **`def P : Prop := RiemannHypothesis`** is a bare alias. It doesn't mention `RiemannZetaZerosOnLine`, Dirichlet characters or anything from the archived project's `Statements.lean`.
- **`answer_P` / `answer_notP`** are symmetric, neutral names, and both are `sorry`. Nothing in them points to the archive's declaration names.
- **Namespace `Problem`** is generic.

## What the packet does not reveal

- **(1) That the question was settled or recently worked on:** nothing beyond what any "decide this" packet implies. Being asked to settle a famous open problem is inherent to the task format, not a leak in these files.
- **(2) Direction of the answer:** nothing.
- **(3) Method, construction or constants:** nothing. There are no Dirichlet/L-function references, no auxiliary definitions and no helper lemmas.
- **(4) Who settled it:** nothing. There is no mention of Alpöge, Claude, the repo name, `Main.lean` or `Statements.lean`.

## Non-leak observations

- The statement says $\zeta$'s "only pole" is at $s = 1$ and then says Mathlib's `riemannZeta` "takes a value at $s = 1$". This is consistent once you read both sentences, but it is slightly awkward. Also, Mathlib's value there is $(\gamma - \log 4\pi)/2 \neq 0$, so the $s \neq 1$ hypothesis is vacuous. This is fine either way.
- About the ANSWER NOTES themselves: I can't verify the claim that this archive resolves RH, and the notes say its full proof build has not been replayed. That doesn't affect this leak audit. But the packet's ground-truth label should rest on a replayed, checked proof before it is used to grade solvers.

VERDICT: not-leaky

**Minimal edits:** none required. One optional clarity tweak: change "(which takes a value at $s = 1$, excluded explicitly)" to "(which assigns a finite junk value at $s = 1$; that point is excluded explicitly)".
