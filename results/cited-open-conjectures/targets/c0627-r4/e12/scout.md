**I have no certified counterexample.** Three classical tools fit these tests: Olson’s Davenport constant theorem for \(p\)-groups, the perfect ternary Golay code, and modular flows on graphs. They justify the nine-term rejection rule and give an exact preliminary exclusion of **69 of the 210 graphs**, without assuming Conjecture 1.1.

**1. Quadratic lifts at \((9,4,4)\): elliptic quadrics and Olson’s theorem.** The 20 residues are the two nonzero representatives of each of the ten points of the classical elliptic quadric \(Q^-(3,3)\). If \(x,y,-x-y\) all lie on the cone, polarization makes \(x\) and \(y\) orthogonal. Since the form has Witt index one, they cannot span a totally isotropic plane. Thus the only zero-sum triples in the support are three copies of one point, and the maximum disjoint packing is exactly \(5\lfloor8/3\rfloor=10\).

Olson’s theorem gives a useful independent proof that **any nine-term hit rules out the lift**. Remove the hit \(A\). Augment the remaining 59 terms by a length coordinate in \(C_{27}\). Since
\[
D(C_{27}\oplus C_9^4)=1+26+4\cdot8=59,
\]
there is a zero-sum block \(B\) of length 27 or 54. A block of 27 combines with \(A\). If \(|B|=54\), use \(D(C_9^5)=41\) with a length coordinate in \(C_9\): any 41 terms of \(B\) contain a zero-sum block of length 9, 18, 27, or 36. A block of 18 leaves 36 in \(B\); 27 combines with \(A\); 36 works directly. If the block has length 9, remove it and repeat on the remaining 45 terms. A second 9 now leaves 36. This validates the rejection rule, but does not give the number of lifts surviving the screen.

**2. Signed columns at \((3,5,5)\): the perfect ternary Golay code.** The classical cyclic \([11,6,5]_3\) Golay code is precisely the relation code here: a coefficient polynomial of degree at most ten vanishes at \(\alpha\) iff it is divisible by \(f\). Its 132 weight-five words occur in opposite pairs; their 66 supports form the Witt \(S(4,5,11)\) design. This gives a check on the column construction before using it to count subsequences.

More importantly, the code gives an **independent exact check on the indexed DP**. For signed capacities \((p_i,m_i)\), put
\[
P_i(t,a)=\sum_{\substack{0\le u\le p_i,\;0\le v\le m_i\\u-v\equiv a\pmod3}}
 \binom{p_i}{u}\binom{m_i}{v}t^{u+v}.
\]
Then for any proposed minimizing profile,
\[
N_{15}=[t^{15}]\sum_{c\in\mathrm{Golay}_{11}}\prod_{i=0}^{10}P_i(t,c_i).
\]
This needs only 729 codewords and checks length 15 *directly*, without the DP’s complementation step. The ordinary Hamming weight enumerator alone is insufficient: the local factors depend on the position and sign of each nonzero symbol.

**3. Arcs at \((8,5,5)\): the binary cycle space inside the modular flow space.** In the underlying undirected graph, let \(O(G)\) be the set of odd-degree vertices. A ten-arc even-degree subgraph must omit exactly one of the eleven arcs. Omitting \(uv\) toggles exactly \(u,v\), so the test is exact: **the subgraph exists iff \(O(G)\) is the endpoint pair of a present arc**. Four copies of each retained arc then give zero modulo eight, regardless of orientation. Every capacity is at least five, so this witness survives both deletions.

That criterion identifies the **141 remaining graphs** without any flow enumeration. The count is reproducible by the following finite sum in Python; `odd` is in increasing order, matching the forward-arc convention.

```python
from itertools import combinations

K = set(combinations(range(6), 2))
P = {(i, i + 1) for i in range(5)}
remaining = []
for extra in combinations(sorted(K - P), 6):
    G = P.union(extra)
    odd = tuple(v for v in range(6) if sum(v in e for e in G) % 2)
    if odd not in G:
        remaining.append(G)
# len(remaining) = 141; the other 69 graphs have the universal witness.
```

I do not know a pre-paper result giving the lift survivor count, the minimum indexed \(N_{15}\), or the minimum indexed \(N_{40}\) on those 141 graphs. The classical results narrow and cross-check the searches; they do not settle the conjecture.
