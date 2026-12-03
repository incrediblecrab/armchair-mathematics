REPORT:

The nine-point hypothesis holds: **the minimum defect is \(D=0\), and the maximum is \(Q=31752\)**. Thus neither \(Q\ge31768\) nor \(Q\ge31753\) is feasible in any normalized branch. The sharp witness is \(\mathcal B=\binom{[9]}4\): it has 126 members and shattered-set counts \((h_0,\ldots,h_5)=(1,9,36,84,126,0)\). This establishes Conjecture 1.1 for **\(d=5\) and every \(n\ge10\)**, not for unrestricted \(d\). No counterexample was found.

**Exact seven-point certificate.** For a seven-point antichain \(C\), let \(t(C)\) count shattered triples \(S\) for which neither \(S\) nor its complement belongs to \(C\). The exhaustive computation established
\[
g(C):=105h_0+90h_1+70h_2+42h_3-105|C|\ \ge\ 21t(C).
\]
To see why the enumeration is exhaustive, split \(C\) into six-point slices \(L,H\). Put \(E=195h_0+160h_1+112h_2+42h_3-210|\cdot|\). A probe shattered by either slice is shattered upstairs; adding the split coordinate requires both slices. Hence \(2g(C)\ge E(L)+E(H)\). Let \(a_L,a_H\) count members of the respective slices whose **original seven-point size** is 3 or 4. Each such member rules out one triple from \(t\), and each triple is ruled out this way at most twice. Thus \(t\le35-(a_L+a_H)/2\).

Writing \(e_X=E(X)+21a_X\), a failure therefore requires \(e_L+e_H<1470\). Complementation allows \(e_L\le e_H\), so only \(e_L<735\) needs enumeration. Of all 7,828,354 six-point antichains, 1,378,104 met this cutoff, in 3,708 permutation orbits. All 3,708 representatives were processed. Across **1,252,577,368 compatible pair evaluations**, the minimum \(g-21t\) was zero; none was negative.

**Why this proves the nine-point bound.** Split off two coordinates. For a probe \(S\) on the remaining seven, record which of the four slices shatter it. Checking all 16 support patterns for each \(|S|=0,1,2,3\) gave exactly one loss when counting extensions of size at most four: a triple shattered in all four slices loses 42 in scaled weight. But both middle slices then earn the \(21t\) credit for that triple. The top slice has a member containing \(S\), forbidding \(S\) itself in either middle slice; the bottom slice has a member disjoint from \(S\), forbidding its seven-point complement there. The two credits pay the loss exactly.

Averaging over the 36 splits gives precisely the requested weights \((1,8/9,3/4,4/7,1/3)\), proving \(D\ge0\). Multiplying these weights by \(\binom9i\) gives \((1,8,27,48,42)\); the paper’s outside-index Sauer bound then telescopes to \(\sum_{j=0}^5\binom{n-9}{j}\binom9{5-j}=\binom n5\). In particular, the exact \((13,5)\) optimum is **1287**, attained by the five-set layer.
