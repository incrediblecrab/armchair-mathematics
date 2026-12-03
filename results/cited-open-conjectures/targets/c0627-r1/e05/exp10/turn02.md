REPORT:
**The split-edge \(K_6\) hypothesis is ruled out.** Every permitted tag assignment on the 85-term sequence has \(N_{45}\ge 11{,}565{,}367{,}296\). This is a lower bound on indexed zero sums, not the full count. It excludes the entire proposed family, not a counterexample elsewhere.

Label the hubs \(0,1\) and delete coordinate \(5\). On each cross edge select \(3y_e\) copies, \(y_e\in\{0,1,2\}\), so its tag vanishes modulo 9. On each non-cross edge in a subset \(J\), select all three copies; their sum divided by three is \(w_e=b_e+2h_{\rm double}+h_{\rm single}\pmod 3\). For \(j=|J|\), the required cross-edge total is \(L=\sum y_e=15-j\), and the required divided sum is \(v=-\sum_{e\in J}w_e\).

Enumerating all \(3^8=6{,}561\) cross profiles, weighted by \(\prod_e\binom{8}{3y_e}\), gave:

| \(j\) | \(L\) | Targets reached in the plane \(v_0+v_1=L\pmod3\) | Minimum indexed choices per target |
|---:|---:|---:|---:|
| 5 | 10 | 81 of 81 | 11,565,367,296 |
| 6 | 9 | 81 of 81 | 23,130,734,592 |
| 7 | 8 | 81 of 81 | 23,750,307,840 |

The target lies in that plane exactly when \(\sum_{e\in J}(w_{e,0}+w_{e,1}-1)=0\pmod3\). Exhausting all \(3^7=2{,}187\) assignments of these seven scalars, the largest compatible \(J\) had size 5 in 84 cases, 6 in 1,374 cases, and 7 in 729 cases. Thus every tag table reaches at least one row. The fully divisible obstruction is real (\(0\notin W_{15}\)), but selecting both lifts on suitable non-cross edges always repairs it.
