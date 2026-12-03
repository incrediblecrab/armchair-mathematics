# Question

Let $n \ge 0$ and let $f : \{0,1\}^n \to \{0,1\}$ be a total Boolean function. For $x \in \{0,1\}^n$ and $B \subseteq \{1, \dots, n\}$, let $x^B$ be $x$ with exactly the coordinates in $B$ flipped.

- The *sensitivity* of $f$ at $x$ is $s(f,x) = |\{\, i : f(x^{\{i\}}) \ne f(x) \,\}|$, and $s(f) = \max_x s(f,x)$.
- The *block sensitivity* of $f$ at $x$, $\mathrm{bs}(f,x)$, is the largest $m$ for which there are pairwise disjoint nonempty sets $B_1, \dots, B_m \subseteq \{1, \dots, n\}$ with $f(x^{B_j}) \ne f(x)$ for every $j$; and $\mathrm{bs}(f) = \max_x \mathrm{bs}(f,x)$.

Let $P$ be the proposition: there is a real constant $C$ such that for every $n \ge 0$ and every total Boolean function $f : \{0,1\}^n \to \{0,1\}$,
$$\mathrm{bs}(f) \ \le\ C\, s(f)^2.$$

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Background: Nisan and Szegedy (1994) asked whether block sensitivity is at most quadratic in sensitivity.

Conventions are those of the formal file: inputs are `Fin n → Bool` and outputs `Bool`; `Problem.flip x B` flips the coordinates in the finset `B`; `Problem.blockSensitivityAt f x` is the largest cardinality of a finset of pairwise disjoint, nonempty, sensitive blocks (`0` if none); `Problem.sensitivity` and `Problem.blockSensitivity` are maxima over all inputs, and the inequality is in `ℝ` after casting both quantities from `ℕ`.
