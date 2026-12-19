REPORT:

**Neither partition action gives a counterexample.** For every \(m\ge2\), the proportion of derangements in \(A_{3m}\) is strictly greater than \(89/325\) both on partitions into three blocks of size \(m\) and on partitions into \(m\) triples. This rules out both families without settling Question 2.24 in general.

The same certificate works because a permutation fixing a partition can have only point-cycle lengths of the form \(rs\): the cycle visits \(r\) blocks, and its length after returning to the first block is accounted for by a cycle of length \(s\) within that block. Thus either partition shape allows only products \(ab\) with \(1\le a\le3\) and \(1\le b\le m\). This excludes every length in
\[
L_m=\{3m/2<j\le2m:\gcd(j,6)=1\},\qquad
H_m=\{2m<j\le3m-2:3\nmid j\},
\]
as well as \(3m-1\). All exceed \(3m/2\), so their events are disjoint. For \(j\in L_m\cup H_m\), the proportion containing a \(j\)-cycle is exactly \(1/j\): at least two points remain, so exactly half the completions are even. A \((3m-1)\)-cycle is even exactly when \(m\) is even. Hence both actions satisfy
\[
\delta\ \ge\ B_m=\sum_{j\in L_m\cup H_m}\frac1j+
\frac{2\mathbf1_{m\text{ even}}}{3m-1}.
\]

**Exact finite check:** For \(2\le m\le52\), only \(B_5=24/143\) falls below the target. The smallest other value is \(B_9=2373021/8171900>89/325\). At \(m=5\), length \(7\) is also excluded and cannot coexist with length \(11\) or \(13\). Counting even cycle types in \(A_{15}\), the proportion containing a \(7\)-cycle is \(6/49\), counting elements with two \(7\)-cycles only once. The certified derangement proportion is therefore at least
\[
\frac6{49}+\frac1{11}+\frac1{13}
=\frac{189796608000}{653837184000}
=\frac{2034}{7007}>\frac{89}{325}.
\]

**All \(m\ge53\):** Increasing \(m\) by \(12\) increases \(|L_m|\) by \(2\) and \(|H_m|\) by \(8\). Thus \(11m/36-|L_m|/2-|H_m|/3\) is periodic; its exact maximum over \(m=2,\ldots,13\) is \(31/36\). Bounding each reciprocal by the reciprocal of its interval’s upper endpoint gives
\[
B_m\ge\frac{|L_m|}{2m}+\frac{|H_m|}{3m}
\ge\frac{11}{36}-\frac{31}{36m}
\ge\frac{46}{159}>\frac{89}{325}.
\]
