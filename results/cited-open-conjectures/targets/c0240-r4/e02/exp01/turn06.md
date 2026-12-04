REPORT:

**No counterexample.** The six-witness rule never exceeded \(2^{n-|B|}\) in the exhaustive search for \(6\le n\le32\) and \(4\le |B|<n\). This rules out the proposed construction in that range, not a counterexample from a different family.

For the four starting parameters, the exact maxima were:

| \(n\) | \(|B|\) | Legal representative pairs \((B,T)\) | Maximum \(M\) | Single-filter size | Ties |
|---:|---:|---:|---:|---:|---:|
| 16 | 6 | 40,768 | 516 | 1,024 | 0 |
| 16 | 7 | 55,944 | 336 | 512 | 0 |
| 18 | 6 | 195,828 | 2,064 | 4,096 | 0 |
| 18 | 7 | 321,780 | 2,048 | 2,048 | 13 |

**The sharp case is a tie without a common translate.** In \(\mathbb Z/18\), take \(H=\{0,3,6,9,12,15\}\), \(B=H\cup\{1\}\), and \(T=(0,1,3,6,9,12)\). Choose the ten triple profiles avoiding shift \(1\), and all profiles of size at least four. The resulting family consists exactly of sets containing \(H\) and at least three points of \(E=\{1,4,7,10,13\}\). Any two members share some \(e\in E\), so their intersection contains \(B+(e-1)=H\cup\{e\}\). Its exact size is
\[
2^7\left(\binom53+\binom54+\binom55\right)=2{,}048=2^{18-7}.
\]
The common intersection is only \(H\). Thus the example attains the conjectured density \(1/128\); it does not exceed it.

The finite search used exact Möbius inversion for the profile weights. Its pruning certificate was \(3M+12\le 2^{n-|B|}\sum_{\{s,t\}\subset T}2^{-d(t-s)}\), where \(d(h)=|B\setminus(B+h)|\): every accepted set contributes at least three witness pairs, and the full set contributes fifteen. Thus equality was not pruned as a loss.

The same test also rules out a strict win for **every prime modulus** \(p\) with \(4\le s=\min(|B|,p-|B|)\le16\). Outside affine intervals, a win needs at least ten pairs of defect two. Two directions up to sign cover at most nine: five pairs in one direction force \(T\) to be six consecutive points in that direction, leaving at most four in any other. The exact computation found at most two defect-two directions for every tested \(s\). To cover unbounded \(p\), normalize one such direction to \(1\) and write the smaller side as two runs \([0,a)\cup(u+[0,b))\), \(a+b=s\). For \(p\le12(s-1)\) the offsets were enumerated directly. Above that cutoff, a collision of distinct difference forms forces \(2u\equiv v\pmod p\) with \(|v|\le4(s-1)\); doubling the coordinates makes each such case an exact integer comparison, with one generic case for all other offsets. Affine intervals themselves are covered by the cited interval theorem.
