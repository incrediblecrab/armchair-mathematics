**The sharp decision-tree budget \(K(f)\le \deg(f)\) fails:** a sign orientation of Kushilevitz’s six-variable cubic has \(K(f)\ge 79/24>3\). This rules out one proposed route, not \(P\): the cubic itself has singleton sum \(3/2<\sqrt3\). I do not know a published resolution of \(P\) from memory, and I have no Lean proof of either answer.

**1. Decision trees: an explicit obstruction.** Write \(L(f)=\sum_i\widehat f(\{i\})\). For an exact tree, let \(p_v\) be the reach probability and \(a_v\) the queried singleton coefficient of the restricted function. The two proposed identities do hold. At a query, the two child means are the parent mean plus or minus \(a_v\), so variance telescopes to \(\sum_v p_va_v^2\). Every *other* singleton coefficient is the average of its two child coefficients, so \(L(f)=\sum_v p_va_v\). Cauchy–Schwarz on the positive terms gives \(L(f)\le\sqrt{K(f)\operatorname{Var}(f)}\).

For the obstruction, take the following triples, writing \(123\) for \(\{1,2,3\}\):
\[
\mathcal B=\{123,124,135,156,146,236,256,245,345,346\},\qquad
f(x)=\tfrac14\left(\sum_{i=1}^6x_i-\sum_{B\in\mathcal B}\prod_{i\in B}x_i\right).
\]
Every pair lies in two triples and every point in five. Counting triples shows that on inputs with respectively zero, one, or two negative signs, \(f\) is respectively \(-1,1,1\). On a negative set \(U\) of size three it is \(2\mathbf1_{U\in\mathcal B}-1\); the remaining weights follow by oddness. Thus this is a Boolean cubic.

Every singleton coefficient is \(1/4\), and every pair coefficient is zero, so **both of the first two queries are charged**, even if the second coordinate is chosen adaptively. After fixing their signs to \(u,v\), the mean is \((u+v)/4\). The four remaining singleton coefficients sum to \(1-uv/2\), because exactly two triples contain the queried pair. Applying the tree inequality to the remaining subtree gives:

| First two signs | Remaining \(L\) | Remaining variance | Lower bound on remaining charge |
|---|---:|---:|---:|
| Equal | \(1/2\) | \(3/4\) | \(1/3\) |
| Opposite | \(3/2\) | \(1\) | \(9/4\) |

The two rows are equiprobable, giving \(K(f)\ge 2+\tfrac12(1/3+9/4)=79/24\). This calculation does **not** exclude \(K(f)=O(d\,\mathrm{polylog}\,d)\). The established maxonomial argument of Midrijānis gives \(D(f)\le d\,\mathrm{bs}(f)\), but it pays for all queries in a maxonomial; it does not supply the needed charge bound.

**2. Gluing and amplification.** The relevant tools are the Walsh form of Shannon expansion and balanced block composition. In the proposed gluing, the coefficient of the fresh singleton is exactly \((\widehat G(\{i\})-\widehat H(\{i\}))/2\). Multiplication by \(t x_i\) toggles membership of \(i\) and inserts \(t\), so for odd parents and odd cap \(d\), matching just the degree-\(d\) coefficients avoiding \(i\) is sufficient and necessary. The bucket test therefore loses no pairs before any heuristic pruning.

Searching **odd** seeds loses nothing for deciding the existence of a universal constant. Disjoint self-composition of an odd seed gives singleton sum \(L(f)^k\) and degree at most \(d^k\): each inner block has mean zero, so only an outer singleton can contribute to a leaf singleton. Hence \(P\) would force \(L(f)\le\sqrt d\) for every odd seed. Conversely, oddify any \(f\) by \(g(x,t)=t f(tx)\). Its old singleton coefficients are unchanged, its fresh one is \(\mathbb Ef\), and its degree is at most \(d+1\). Flipping the fresh coordinate if necessary gives \(L(g)\ge L(f)\). Thus a sharp bound for odd seeds would imply \(P\) for all functions, including biased ones.

**3. The quintic lattice.** The established tools here are Fourier granularity, Boolean-lattice Möbius inversion, and Parseval. The modulus test is exact: the coefficient of the zero-one monomial indexed by \(T\) in \(\sum_S a_S\chi_S\) is \((-2)^{|T|}\sum_{S\supseteq T}a_S\). Thus the congruences make every value \(16\bmod 32\); the norm bound forces every value to be exactly \(\pm16\). This is an affine lattice-coset search, not an unconstrained shortest-vector search.

Two exact pruning rules look useful:

- The odd quintic entries form a simplicial cycle over \(\mathbb F_2\): every four-set has even incidence. Fix a pivot vertex. The odd five-sets **avoiding** it determine all odd five-sets containing it, by the four-set equations. This is the standard coning argument and requires no symmetry assumption on the function.
- For the stated singleton vector and profile, Booleanity spends **exactly** the 30 units of slack:
  \[
  \sum_{|S|=3}a_S(a_S+1)+\sum_{|S|=5}a_S(a_S-1)=30.
  \]
  Every summand is a nonnegative even integer. Hence at most 15 entries can depart from the preferred cubic alphabet \(\{-1,0\}\) or quintic alphabet \(\{0,1\}\), **combined**.

**General partial bounds.** The elementary upper bound is \(\sum_i|\widehat f(\{i\})|\le\sum_i\mathrm{Inf}_i(f)=\sum_S |S|\widehat f(S)^2\le d\). Majority has \(L(f)\sim\sqrt{2d/\pi}\) on odd \(d\) bits, so the proposed exponent cannot be lowered. The square-root bound does hold for symmetric Boolean functions: their weight profile is a polynomial \(q\) of degree at most \(d\), and for nonconstant \(q\), \(q^2-1\) has \(n+1\) roots, forcing \(n+1\le 2d\); Parseval then gives \(L(f)\le\sqrt n\le\sqrt{2d}\). None of these bounds settles the general case.
