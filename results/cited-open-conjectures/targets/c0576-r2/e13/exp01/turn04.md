REPORT:
The fixed-\(Q=-2\) spike hypothesis is **ruled out by nefness**. Exact binary-span enumeration found 51,407,550 labelled, unordered quadruples of pairwise-spanning rank-four flats. **None admits a nef completion**, even with real heights and no symmetry restriction. All 114 quadruples invariant under \((123)(456)\) are included.

The certificate uses Definition 1.1. On an interval \([P,B]\), the available mass is \(z(B)-z(P)\), and each intermediate \(G\) demands at least \(z(G)-z(P)\) on \(G\setminus P\). Demands on disjoint differences can be added: \([\varnothing,B]\) gives monotonicity from nonnegative point masses, so every atom of \([P,B]\) has nonnegative aggregate mass. The enumeration classified quadruples by their first obstruction:

| Obstruction | All quadruples | Invariant |
|---|---:|---:|
| Two marks meet in rank at most one | 51,240,960 | 96 |
| Three marks share a rank-two flat | 82,080 | 0 |
| Three marks meet in a point | 84,510 | 18 |

For two marks \(F_i,F_j\), put \(P=F_i\cap F_j\). Their disjoint demands on \([P,E]\) give \(2(4-z(P))\le 7-z(P)\), hence \(z(P)\ge1\). Since they span, \(\operatorname{rk}(P)\le2\). This excludes the first row and forces **every surviving pair meet to have rank two and height exactly one**.

If three marks share such a \(P\), their demands outside \(P\) are disjoint: they require \(3(4-1)=9\) from supply \(7-1=6\). If instead \(X=P\cap F_k\) is a point, then \(H=P\vee F_k\) has rank five and contains a mark, so \(z(H)=4\). On \([X,H]\), \(P\) and \(F_k\) demand \(1+4=5\) from supply \(4\).

For an explicit invariant example, use bits \(0\!:\!5\) for \(e_i\), \(6\!:\!11\) for \(e_i+t\), and bit 12 for \(t\). The marks \((27,45,54,4551)\) give \(P=27\cap45=9\), \(X=9\cap4551=1\), and \(H=9\vee4551=5071\), realizing the exact \(5>4\) obstruction.

There were no nef survivors requiring a volume or Euler computation. This excludes the proposed family, not the general conjecture.
