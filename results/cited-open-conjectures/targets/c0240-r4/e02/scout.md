**Hypothesis 2 can be ruled out without assuming multiplier symmetry.** The exact maxima are **512** at \(p=19\) and **2,048** at \(p=23\), both attained by a single filter. I do not know a certified counterexample to the general conjecture.

**2. Quadratic-residue difference sets.** Write \(k=|D|\). Any two distinct translates of \(D\) meet in exactly \(\lambda=k(k-1)/(p-1)\) points: the multiplicity of a nonzero difference is unchanged by square multiplication or negation, and \(-1\) is a nonsquare for both primes. Thus \((k,\lambda)=(9,4)\) or \((11,5)\); in particular, \(k=2\lambda+1\).

For a hole \(X=S^c\), let \(W(X)=\{t:X\subseteq D+t\}\). The paper’s condition is exactly that every two witness sets intersect, including self-pairs. There are three cases:

1. If some \(W(X)=\{a\}\), every hole lies in \(D+a\), giving at most \(2^k\) holes.
2. If the smallest witness set is \(\{a,b\}\), every hole lies in \(D+a\) or \(D+b\). Each hole also lies in at least two distinct translates, so has size at most \(\lambda\). The two blocks therefore cover at most \(2\sum_{j=0}^{\lambda}\binom{k}{j}=2^k\) eligible holes.
3. If every witness set has size at least three, each hole of size at least three is counted in at least three unordered block-pair intersections. Counting smaller holes separately gives the upper bound
   \[
   1+p+\binom p2+
   \left\lfloor\frac{\binom p2}{3}\sum_{j=3}^{\lambda}\binom{\lambda}{j}\right\rfloor.
   \]
   This is **476** at \(19\) and **1,626** at \(23\).

All \(2^k\) submasks of \(D\) are compatible holes, proving attainment.

**1. Six translates: use a second-moment sieve before Möbius inversion.** Put \(d(h)=|B\setminus(B+h)|\). Every set accepted by the proposed rule contains at least three witness pairs, so double counting gives
\[
3M\le 2^{n-|B|}\sum_{\{s,t\}\subset T}2^{-d(t-s)}.
\]
A strict win requires the sum to exceed \(3\). Consequently, **either some pair has \(d=1\), or at least ten of the fifteen pairs have \(d=2\)**: otherwise the sum is at most \(9/4+6/8=3\). This gives an exact rejection test using only pair overlaps, before computing any triple weights.

**3. Agreement codes: use Delsarte’s classical code–anticode bound.** In the 512-element quotient, look for a set \(I\) such that every nonzero difference between its elements is a coset containing **at least one bad word**. For any proposed clique \(K\), addition on \(K\times I\) is injective: a collision would make the same nonzero difference both quotient-good and not quotient-good. Thus an \(I\) of size **16** excludes a 33-coset clique; size **32** excludes a 17-coset clique.

A stronger certificate worth testing first is a binary \(|B|\times11\) matrix whose columns on **every** \(B+t\) form a basis. Every nonzero row-space word is then nonzero on every translate, so an agreement family meets each row-space coset at most once. One such matrix proves the conjectured bound for that \(B\) for **all** toggle spaces at once; the matrix need not itself be cyclic.
