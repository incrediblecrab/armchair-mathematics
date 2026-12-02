REPORT:

**The five-parameter CRT-band family is ruled out for every \(k\ge1\).** Every admissible set contains a diagonal cube \(B_3(x,x,x)=\{x,2x,3x\}\) modulo \(N\). No full Schur-triple test was needed. This eliminates the proposed family, not counterexamples to the conjecture in general.

It suffices to test \(h=\lfloor(m-6)/8\rfloor\): decreasing \(h\) only adds elements, so every witness persists.

| \(N\) | Maximum \(h\) | \(\lvert A\rvert\) vs. \(5N/8\) | Parameter tuples covered at maximum \(h\) | Diagonal-free |
|---:|---:|---:|---:|---:|
| 256 | 9 | 161 vs. 160 | 20,351,040 | 0 |
| 16,384 | 681 | 10,241 vs. 10,240 | 431,166,402,952,236 | 0 |

At \(N=256\), the exact minimum was **26 distinct diagonal witnesses**, attained by seven tuples. One minimizer is \((k,d,b,u,v,h)=(1,71,0,30,85,9)\). For example, \(x=93\) gives the cube \(\{93,186,23\}\); the three \(t\)-values are \(58,31,18\), respectively, and all three selected rows are \(2\).

**Why the computation covers all larger \(k\):** Write \(s=(dx\bmod m)/m\). The exact interval test covered all 1,622,016 boxes for \((d/m,b/m,u/m,v/m)\). In each box it certified a wraparound zone, a residue \(x\bmod3\), and an interval of \(s\) of width \(1/16\) on which all three multiples are selected. It tested whole intervals, not midpoints.

Choose \(1\le q\le16\) and an integer \(\ell\) so that \(|E|=|3qd-\ell m|\le m/17\), by the circle pigeonhole principle. Within the certified zone and row, stepping \(x\) by \(3q\) advances \(s\) by \(E/m\) modulo one. If \(|E|\ge7q\), these steps span a full turn because \(m\ge42(q+2)\), and their spacing is at most \(1/17\). They therefore hit the certified interval of width \(1/16\).

For \(|E|<7q\), reducing by \(\gcd(q,\ell)\) and enumerating \(m\bmod 3q\) using \(m'=64m+21\), starting at \(m=349525\) for \(k=3\), gave **3,386 exceptional slope types** to check. For each type, the computation tested integers \(x\equiv R\pmod{3q}\) nearest to \(m(2i+1)/64\), enclosing all three modular phases with integer bounds valid for every \(m\ge349525\). **Zero type–parameter boxes remained unresolved.**
