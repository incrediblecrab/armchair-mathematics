REPORT:

**\(F_4(2)\) on the 69,888 cosets of \(B_4(2)\cong\mathrm{Sp}_8(2)\) is not a counterexample.** The exact derangement count and signed margin are
\[
D=1{,}575{,}353{,}238{,}220{,}800,\qquad
\delta=\frac{33{,}517{,}013}{70{,}447{,}104}\approx0.475776,\qquad
325D-89|G|=217{,}299{,}534{,}722{,}150{,}400>0.
\]
The **Tits control** on 2,925 points gave \(D=4{,}921{,}344\), \(\delta=89/325\), and signed margin zero. The proposed \(F_4(2)\) action therefore clears the bound, rather than tying it. This does not decide the universal question.

**Exact certificate.** GAP was unavailable, so I counted fixed cosets directly. In the 26-dimensional characteristic-two Chevalley module, the orbit of the short coroot \(h_{e_4}\) had 69,888 vectors. The subsystem with roots \(\{\pm e_i,\ \pm e_i\pm e_j\}\) fixes that vector and has order \(47{,}377{,}612{,}800=|G|/69{,}888\), so the orbit is the specified coset action.

I enumerated the 81 stabilizer classes using rational canonical forms on the natural 8-space and their invariant nonsingular alternating forms. The pairs below are \((f,n_f)\), where \(n_f\) is the number of **stabilizer elements** fixing exactly \(f\) of the 69,888 vectors:
```text
(1,19214386560) (3,2632089600) (4,11316940800) (5,5428684800)
(7,3684925440) (9,400982400) (12,779878400) (13,171085824)
(16,1855143360) (17,174787200) (28,1128038400) (32,329011200)
(48,92534400) (57,620160) (64,15422400) (80,77112000)
(96,65802240) (192,1285200) (256,1285455) (336,3655680)
(448,3855600) (1280,80325) (5376,5355) (69888,1)
```
These counts sum to \(|H|\). Across all point stabilizers, an element fixing \(f>0\) points is counted exactly \(f\) times. Thus the certificate gives the full count without any class-label matching:
\[
D=3{,}311{,}126{,}603{,}366{,}400-69{,}888\sum_f\frac{n_f}{f}.
\]

**Missing parent classes.** I did not obtain the complete ATLAS label list. The unique order-13 class \(13A\) is missing and has size \(254{,}702{,}046{,}412{,}800=|G|/13\). The following is the computed breakdown of *all* derangements that fix a point in the graph-twisted companion action. Here \(f'\) is the number of companion fixed points; entries are exact parent element counts, not necessarily individual class sizes.

| Order | \(f'\) : parent element count |
|---:|:---|
| 4 | 64: 16841260800; 192: 467812800; 448: 601473600 |
| 7 | 28: 2815583846400 |
| 8 | 16: 4311362764800 |
| 9 | 3: 61317159321600 |
| 12 | 1: 8622725529600; 4: 34490902118400; 9: 2874241843200; 12: 3832322457600 |
| 14 | 4: 59127260774400 |
| 18 | 1: 183951477964800 |
| 21 | 1: 157672695398400 |
| 24 | 1: 137963608473600 |

The other **918,355,987,180,800** elements fix no point in *either* action, including \(13A\). Even this common subset alone exceeds the proposed threshold: its signed margin is \(3{,}775{,}428{,}134{,}150{,}400>0\).
