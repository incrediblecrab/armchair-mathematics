**I know of no certified counterexample to Conjecture 2.11.** The weighted-path identity has a precise literature explanation, and the proposed binary masks do tie on colored triples. Neither gives equality of the stable principal specializations of two ordinary trees.

1. **Weighted paths: use composition factor reversal.** Billera, Thomas and van Willigenburg’s work on equality of ribbon Schur functions gives the first identity directly. In their composition product,
   \[
   (1,2)\circ(a,b)=(a,b,a,a+b,b).
   \]
   Reversing just the factor \((a,b)\) gives \((b,a,b,a+b,a)\) and preserves the multiset of partitions obtained by coarsening, **including multiplicities**. Take \(a=1,b=4\): since there are only three copies of each atom, every component sum uniquely decodes the pair \((i,j)\) of atom counts, hence the component profile product \(f^ig^j\). This explains why *all* the cut terms in the proposed \(fg\) identity match. It does not imply the remaining identity involving \(S_A,S_B\); that is exactly where the ordinary-tree lift needs testing.

2. **Binary switches: use colored subset orbits, with a four-site control.** Pólya’s enumeration under iterated child swaps is the relevant classical technique. For the given seeds, the colored-triple tie can also be checked without enumeration. Write \(A=1100\), \(B=1010\); the masks are \(AA|BB\) and \(AB|AB\). Triples inside one block match because the block multisets match. For a \(2+1\) split, the singleton’s block has two sites of each color whether it lies in the same or opposite half as the pair. For three distinct blocks, every block is balanced. But one four-site orbit **does** separate the masks: count choices of a marked sibling pair in each of two blocks in the same half. The counts are **1 versus 0**. This gives a control for the orbit-grouping code and proves the seeds are inequivalent under core symmetries; it does not prove a specialization mismatch. A related source of candidate pairs is Aliste-Prieto, de Mier and Zamora’s construction of nonisomorphic trees with equal restricted \(U\)-polynomials. Their restriction bounds edge deletions, not uncontracted switches, so the two guarantees should not be identified.

3. **Branching cores: keep the omitted forest, not just the subtree count.** Eisenstat and Gordon constructed nonisomorphic caterpillars with identical subtree data; Martin, Morin and Wagner related the subtree polynomial to \(X_T\). These are useful comparison families, but the large-pole test needs finer information. Writing \(S_G=\operatorname{ps}(X_G)\), Stanley’s edge-subset expansion gives, for \(r>n/2\) and \(\zeta\) primitive of order \(r\),
   \[
   \left.(1-q^r)S_T(q)\right|_{q=\zeta}
   =(-1)^{r-1}\!\!\sum_{\substack{|U|=r\\T[U]\text{ connected}}}S_{T-U}(\zeta).
   \]
   Only a component of size \(r\) can supply the pole, and it is unique. Thus, beyond the guaranteed range, group omissions by **complement forest isomorphism type**. If the type counts differ, evaluate their signed difference at \(\zeta\): unequal counts alone need not separate the residues.

For an exact final certificate, the same expansion gives
\[
D_nS_T=\sum_{F\subseteq E(T)}(-1)^{|F|}
\frac{\prod_{i=1}^{n}(1-q^i)}
{\prod_{C\in\operatorname{comp}(V,F)}(1-q^{|C|})},
\qquad D_n=\prod_{i=1}^{n}(1-q^i).
\]
Each quotient is an integer polynomial: at most \(\lfloor n/d\rfloor\) component sizes are divisible by any \(d\). This supplies the coefficient-vector target independently of the rooted recurrence. A modular mismatch rules out a pair; none of the literature identities above supplies a pair with equal integer vectors.
