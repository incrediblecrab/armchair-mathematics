REPORT:

**Neither family contains a counterexample.** For every \(k,m\ge4\), the derangement proportion is at least \(1/3\) in both actions. This exceeds \(89/325\) by \(58/975\), without a parameter scan. Question 2.24 remains open outside these exclusions.

**Complementary halves.** An odd cycle of length \(j>k\) prevents a permutation from fixing an unordered partition into two \(k\)-sets: the cycle cannot fit in either half, and exchanging the halves would force every cycle to have even length. These long-cycle events are disjoint. In \(A_{2k}\) each has proportion \(1/j\), since half the permutations of the remaining letters are even, except at \(j=2k-1\), where all such permutations are even. Their exact total proportion is therefore
\[
B_k=\sum_{\substack{k<j<2k\\j\ \mathrm{odd}}}\frac1j+\frac1{2k-1}.
\]
For even \(h\), let \(S_h\) denote the sum alone. Its \(h/2\) denominators have mean \(3h/2\), so Cauchy–Schwarz gives \(S_h\ge (h/2)/(3h/2)=1/3\). For even \(k\), \(B_k>S_k\); for odd \(k\),
\[
B_k=S_{k+1}+\frac1{2k-1}-\frac1{2k+1}>S_{k+1}.
\]
Thus \(B_k>1/3\) in both parities.

**Perfect matchings.** If a permutation fixes a matching and fixes a letter, it must also fix that letter’s partner. Thus every permutation with exactly one fixed letter deranges on matchings. Choosing that letter and requiring no others to be fixed gives its exact proportion as the natural derangement proportion of \(A_{2m-1}\), since \(2m\,|A_{2m-1}|=|A_{2m}|\). This natural action is 3-transitive, so third-order inclusion–exclusion gives at least \(1-1+1/2-1/6=1/3\).

**Exact counts at \(k=m=4\).** In \(A_8\), the cycle types deranging on halves are \((7,1),(5,3),(5,1^3)\): they have an odd cycle and no submultiset of lengths summing to four. On matchings, the deranging types are those three plus \((3,2^2,1),(3,1^5)\): odd cycles must be paired with cycles of the same length, whereas each even cycle can be matched internally. Summing \(2/\prod_j j^{a_j}a_j!\) over the listed types gives
\[
\delta_{\rm halves}=\frac{9792}{20160}=\frac{17}{35},
\qquad
\delta_{\rm matchings}=\frac{11584}{20160}=\frac{181}{315}.
\]
The two lower-bound proportions tend respectively to \((\log 2)/2\) and \(1/e\); neither exclusion relies on monotonicity of the full derangement proportion.
