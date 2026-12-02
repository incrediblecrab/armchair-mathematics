**I know of no pre-paper counterexample.** Talbot’s theorem on intersecting families of separated sets gives a concrete exclusion: the proposed ear-mask search, restricted to masks of size at least three, has weight at most **422 for \(n=10\)** and **1,428 for \(n=11\)**. Both are below the ear-star sizes, 429 and 1,430. These bounds do not require the extra condition that every pair \(\{i,i+2\}\) occur. They do not settle \(n=12\) or either unrestricted-chord search.

**Ear masks: Talbot’s separated-set theorem and Katona’s circle method.** Talbot’s *Intersecting families of separated sets* (2003) bounds the number of selected \(k\)-ear masks by \(b_{n,k}=\binom{n-k-1}{k-1}\): ears in one triangulation are cyclically nonadjacent, exactly the separation condition. The theorem bounds *counts*, not Catalan weights. The following calculation bridges that gap.

In a cyclic gap of length \(d\) between selected ears, the available additional ear positions form a path on \(\max(0,d-3)\) vertices. Thus the independent subsets of those paths enumerate precisely the supersets in the question’s inclusion–exclusion formula. Evaluating it gives the table below. Each row uses a baseline weight \(w_0\); every shape weighing more is listed by its unordered cyclic gaps. The last column is \(b_{n,k}w_0+\sum (w-w_0)\,\mathrm{cap}\).

| \(n,k\) | \(b_{n,k}\) | \(w_0\) | Exceptional gaps: (exact weight, cap on number selected) | Weight bound |
|---|---:|---:|---|---:|
| 10, 3 | 15 | 14 | \((4,3,3):(28,3)\); \((4,4,2):(19,5)\) | 277 |
| 11, 3 | 21 | 20 | \((4,4,3):(62,3)\); \((5,3,3):(48,3)\); \((5,4,2):(34,8)\) | 742 |
| 11, 4 | 20 | 28 | \((3,3,3,2):(42,4)\) | 616 |

The caps have short certificates. The shapes capped at 3 or 4 are intervals of that length after reordering the cycle by a coprime step; Katona’s interval bound applies. For \((4,4,2)\), masks on opposite parities are disjoint, and there are only five masks of that shape on either parity. For \((5,4,2)\), there are two translation orbits. If \(I\) indexes selected translates of a representative \(A\), pairwise intersection forces \(I-I\subseteq A-A\). Since \(|A-A|\le7\), Cauchy–Davenport in \(\mathbb Z_{11}\) gives \(|I|\le4\), hence eight across both orbits. For the remaining layers the crude bound \(b_{n,k}C_{n-k-2}\) suffices. The totals are \(277+140+5=422\) and \(742+616+70=1{,}428\).

**Star exchanges: Hilton–Milner and Ahlswede–Khachatrian.** The Hilton–Milner construction is the one-outsider model: keep the outsider and exactly those star members meeting it. The two-out-of-three rule is the \(t=1,i=1\) instance of the Ahlswede–Khachatrian complete-intersection construction. These are construction templates; their uniform-set extremal theorems do not give an upper bound for triangulations. For the specified seed triple, an exact check on the matching input is
\[
|P|=3C_{n-5}+C_{n-4}-4C_{n-6}
=\begin{cases}202&n=10,\\657&n=11.\end{cases}
\]
Indeed, the three pair counts are \(2C_{n-5},2C_{n-5},C_{n-4}\); subtract the triple count \(2C_{n-6}\) twice, then subtract \(C_{n-5}\) star members containing both noncrossing ears. A matching of 202 or 657 disjoint pairs, respectively, would therefore exclude **every** exchange from that seed pool by Hall’s theorem. The pool counts alone do not establish saturation.

**Reflection: coloring bounds for maximum clique.** A classical exact-search technique, as in Tomita–Seki (2003), is to color the **compatibility graph**, not its complement. A proper coloring of the retained orbit graph with 214 colors would be a directly checkable exclusion: for each same-color pair \(T,U\), verify that \(T\cap U\) or \(T\cap rU\) is empty. One source of certified conflicts is one-step rotation \(R\): \(T\cap RT=\varnothing\), because a chord and its one-step rotate cross. This supplies incompatible orbit pairs whenever both orbits are retained, but is not itself a 214-color certificate.
