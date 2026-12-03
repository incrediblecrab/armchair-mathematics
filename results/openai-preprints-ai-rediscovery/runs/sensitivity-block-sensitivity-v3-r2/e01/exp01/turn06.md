REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The composition argument does establish that a single finite fractional packing of mass greater than \(s(f)^2\) would refute \(P\). The search found no such witness. Its strongest exclusion is dimension-independent: **the maximum fractional block sensitivity among functions with \(s(f)\le 2\) is exactly \(3\)**. This exclusion uses an exhaustive SAT computation, not a Lean certificate.

**Amplification.** Translate the witness input to zero and complement the output if necessary, preserving sensitivity and sensitive blocks. Suppose there are \(m>d s^2\) sensitive block occurrences at zero, each coordinate used at most \(d\) times, where \(s=s(f)\) and \(d>0\). Any strict fractional violation gives such integers: rounding each of finitely many weights down to a multiple of \(1/d\) preserves feasibility and, for sufficiently large \(d\), preserves the strict violation.

Let \(h(0)=0\) have \(t\) disjoint sensitive blocks at zero. In \(f\circ h\), give each outer coordinate its own copy of \(h\). Partition the inner witnesses into \(\lfloor t/d\rfloor\) batches of \(d\). At each outer coordinate, assign distinct slots to the occurrences containing it. For each batch and occurrence \(A\), take the union, over \(i\in A\), of the assigned inner block in row \(i\). Flipping this union changes precisely the row outputs in \(A\), so the union is sensitive. Two unions sharing an inner coordinate would have to use the same row, batch, and slot, hence the same occurrence. This gives \(m\lfloor t/d\rfloor\) disjoint blocks. Also \(s(f\circ h)\le s(f)s(h)\): a sensitive coordinate must lie in an outer-sensitive row and be inner-sensitive within that row.

Set \(T=ds^2+1\) and seed with OR on \(dT\) bits. After \(k\) compositions there are at least
\[
t_k=d\,s^{2k}(k+T)
\]
disjoint witnesses, with sensitivity at most \(dT\,s^k\). At \(k=0\) the singleton witnesses suffice. For the induction step, \(m-ds^2\ge1\) and \(k+T\ge ds^2\), so
\[
m(k+T)\ge ds^2(k+T+1),\qquad m\lfloor t_k/d\rfloor\ge t_{k+1}.
\]
A sensitive block implies \(s>0\), since a path to its endpoint crosses a sensitive edge. Thus the ratio of block sensitivity to squared sensitivity is at least \((k+T)/(dT^2)\), which is unbounded. All product coordinate sets can be relabeled as `Fin n`. Conversely, if no fractional violation exists, disjoint blocks with unit weights give \(P\) with \(C=1\). This proves the equivalence mathematically; it does not decide which side holds.

**Exact search.** The table gives the maximum fractional packing mass over all inputs and all functions on \(n\) bits with \(s(f)\le k\). The search enumerated antichains of minimal sensitive blocks up to coordinate permutation, checked LP optima by rational primal and dual certificates, and used SAT to test whether an antichain admits a truth table of the required sensitivity.

| \(n\) | Antichain orbits | Maxima for \(k=0,\ldots,n\) |
|---:|---:|---|
| 0 | 1 | 0 |
| 1 | 2 | 0, 1 |
| 2 | 4 | 0, 1, 2 |
| 3 | 9 | 0, 1, 2, 3 |
| 4 | 29 | 0, 1, 3, 3, 4 |
| 5 | 209 | 0, 1, 3, 4, 4, 5 |

For the dimension-independent exclusion, shrink each block to a minimal sensitive subblock; this cannot increase congestion. A minimal block has size at most \(s(f)\), since deleting any coordinate at its endpoint changes the output. For \(s(f)\le2\), the resulting system consists of isolated singletons and graph edges. An extreme optimal fractional matching consists of unit components and odd cycles of half-weight edges. Indeed, on the strictly fractional edges there must be at least as many tight vertex constraints as edges, or a nonzero perturbation in their kernel contradicts extremality. Each tight vertex has degree at least two, so degree counting forces equality and every component is a cycle. Alternating perturbation excludes even cycles; tightness forces weight \(1/2\) on odd cycles.

Starting from mass greater than \(3\), delete a unit component or replace an odd cycle by a maximum matching whenever the result still exceeds \(3\). These operations lose \(1\) and \(1/2\), respectively. The terminal mass is therefore \(4\) with only unit components, or \(7/2\) with a cycle. There are at most two singleton components because they are sensitive coordinates at zero. Writing `1` for a singleton, `2` for a unit edge, and odd numbers for cycle lengths, the resulting profiles are exactly
\[
(7),\ (1,5),\ (2,5),\ (1,1,3),\ (1,2,3),\ (2,2,3),\
(1,1,2,2),\ (1,2,2,2),\ (2,2,2,2).
\]
Fix unused coordinates to zero; sensitivity cannot increase. For each profile, SAT required value zero at the origin and at singleton endpoints of minimal pairs, value one on the specified blocks, and at most two disagreeing neighbors at every vertex. **All nine instances returned UNSAT.** The \(n=4\) computation attains \(3\). The majority-of-three over two-bit parities test also gave the predicted three disjoint lifts, with block sensitivity exactly \(3\) at zero and global sensitivity \(4\).

**Lean status.** The reusable Lean text is the Turn 5 prefix from `structure PackingAt` through `sensitivity_packedComp` inclusive; those declarations elaborated without errors. It includes `PackingAt.card_le`, `rowLift_sensitive`, and `PackingAt.liftSlots`. The disjoint-only `PackingAt.product` is given separately in Turn 2. The full Turn 5 block did **not** compile: `packingEmb` had a `Fin.val` type mismatch, the transport to `Fin n` and the capacity argument encountered instance mismatches, the subtype cardinality simplification failed, and the final `dsimp only` made no progress. Consequently `P_iff_fractional_bound` is not a verified Lean theorem here.

The lifting mechanism works; finding a winning outer function remains the bottleneck. A witness must have \(s\ge3\), since at \(s\le1\) all minimal blocks are singletons. It must also have **at least 16 coordinates**: if its total fractional mass is \(W\) and its singleton mass is \(u\le s\), total coordinate load gives \(2W-u\le n\). Thus \(W>s^2\) requires \(n>2s^2-s\).
