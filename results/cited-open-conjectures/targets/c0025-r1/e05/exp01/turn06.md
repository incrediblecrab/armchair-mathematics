REPORT:

**\(F_4(2)\) on the 69,888 cosets of \(\mathrm{Sp}_8(2)\) is not a counterexample.** The exact derangement count and proportion are
\[
D=1{,}575{,}353{,}238{,}220{,}800,\qquad
\delta=\frac{33{,}517{,}013}{70{,}447{,}104}\approx 0.47578.
\]
Thus \(325D-89|F_4(2)|=217{,}299{,}534{,}722{,}150{,}400>0\). The actual proportion is **above** even the Weyl-group benchmark \(1/3\). This rules out the proposed action, not a counterexample elsewhere.

**Exact counting certificate.** I used one embedding \(H=\mathrm{Sp}_8(2)<G=F_4(2)\). In the 26-dimensional Chevalley module over \(\mathbf F_2\), the \(B_4\) subsystem fixes an axis short-coroot vector. Its computed \(G\)-orbit has size \(69{,}888=|G|/|H|\), so its stabilizer is exactly \(H\). I counted fixed vectors in this orbit for representatives of all 81 \(H\)-classes. Below, \(a_f\) is the number of **elements** of \(H\) fixing exactly \(f\) orbit points.

| \(f\) | \(a_f\) | \(f\) | \(a_f\) | \(f\) | \(a_f\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 19214386560 | 16 | 1855143360 | 96 | 65802240 |
| 3 | 2632089600 | 17 | 174787200 | 192 | 1285200 |
| 4 | 11316940800 | 28 | 1128038400 | 256 | 1285455 |
| 5 | 5428684800 | 32 | 329011200 | 336 | 3655680 |
| 7 | 3684925440 | 48 | 92534400 | 448 | 3855600 |
| 9 | 400982400 | 57 | 620160 | 1280 | 80325 |
| 12 | 779878400 | 64 | 15422400 | 5376 | 5355 |
| 13 | 171085824 | 80 | 77112000 | 69888 | 1 |

The entries sum to \(|H|=47{,}377{,}612{,}800\). An element fixing \(f>0\) cosets contributes \(1/f\) at each of those cosets, hence contributes exactly once to the nonderangement count. By transitivity,
\[
|G|-D=69{,}888\sum_f\frac{a_f}{f}
      =1{,}735{,}773{,}365{,}145{,}600.
\]
This gives the exact total without combining fusion images from different embeddings.

**Missed-class cross-check.** Seven individually distinguished \(G\)-classes already suffice to exclude a counterexample:

| Element order | Distinct missed classes | Size of each class |
|---:|---:|---:|
| 13 | 1 | 254,702,046,412,800 |
| 18 | 1 | 183,951,477,964,800 |
| 21 | 1 | 157,672,695,398,400 |
| 24 | 2 | 68,981,804,236,800 |
| 28 | 2 | 118,254,521,548,800 |

Their contribution alone is
\[
\frac1{13}+\frac1{18}+\frac1{21}+\frac2{48}+\frac2{28}
=\frac{1921}{6552}>\frac{89}{325}.
\]
I did not obtain a complete list of missed \(G\)-class labels and sizes. The exact value of \(D\) comes from the exhaustive stabilizer count above, not from treating this partial list as complete.
