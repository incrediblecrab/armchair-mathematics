REPORT:

**No qualifying counterexample was found.** At \(a=12\), the computation excludes all five tallest-plane orbits at each of the heights \(4,5,10,11\): **20 of the 40 orbit–height shards**. Heights \(6,7,8,9\) remain open. Here \(V=\deg(D^3)\) and \(P=-\chi_M([L_D^{-1}])\); a counterexample needs \(V\ge1\) and \(P\le-1\).

| Tallest plane height | Exact result on the requested support |
|---|---|
| 4 | \(V-16P\le-48\), so \(V\ge1\) implies \(P\ge4\). |
| 5 | \(V\ge1\) implies \(P\ge2\), by exact integer pricing of the line and plane profiles, split by the matching of lines of height at least three. |
| 10 | Eight reduced height vectors survived disjoint packing: four with \((V,P)=(32,-1)\), four with \((24,-1)\). Every one failed a rational point-interval inequality. |
| 11 | \(P=0\). Outside a tallest plane all nonpencil heights are at most one, and the total excess in each inside-line pencil is at most one; its Euler terms cancel exactly. |

**An explicit rejected example shows why simultaneous point demands matter.** Write digit strings for flats. Set \(b_{15}=b_{16}=b_{25}=b_{26}=4\), \(b_{36}=b_{37}=2\), and all other line heights to zero. Set \(c_{1256}=10\). For every other plane, start at zero, add four if it contains one of \(15,16,25,26\), and add two once if it contains \(36\) or \(37\) or equals \(245\) or \(1458\). The rank-four formulas give \((V,P)=(32,-1)\). But on \([\{5\},E]\), weight the demands from \(245,1256,357,1458\) by \(\tfrac12,\tfrac12,1,\tfrac12\), respectively. Each element outside \(5\) is charged at most once, while the required weight is
\[
\tfrac12(6)+\tfrac12(10)+2+\tfrac12(6)=13>12.
\]
Thus this divisor is **not nef**, despite passing the disjoint-packing tests.

Among the open heights, height \(6\) now requires **exactly one** line above height three, of height five or six. Across heights \(6\)–\(9\), two skew lines of heights \(u,v\ge2\) cannot give a hit when \(u+v\ge10\). At sum nine, all 19 ordered skew-pair orbits were excluded for \((7,2)\) and \((5,4)\), but only 7 of 19 for \((6,3)\); the other 12 timed out and are **not** counted as exclusions. The evidence favors the conjecture, but does not settle even the full \(a=12\) Vámos case.
