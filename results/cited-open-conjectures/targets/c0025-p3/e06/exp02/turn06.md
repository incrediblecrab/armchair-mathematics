REPORT:

**\(F_4(2)\) on the 69,888 cosets of \(\mathrm{Sp}_8(2)\) is not a counterexample.** The exact derangement count and proportion are
\[
D=1{,}575{,}353{,}238{,}220{,}800,\qquad
\delta=\frac{D}{3{,}311{,}126{,}603{,}366{,}400}
=\frac{33{,}517{,}013}{70{,}447{,}104}.
\]
Thus \(325D-89|G|=\mathbf{217{,}299{,}534{,}722{,}150{,}400}>0\). The actual proportion is about **47.58%**, above even the Weyl-group fraction of \(1/3\).

**Exact certificate.** Let \(a_f\) count elements of the stabilizer \(H=\mathrm{Sp}_8(2)\) fixing exactly \(f\) cosets. The complete nonzero histogram is:

| \(f\) | \(a_f\) | \(f\) | \(a_f\) | \(f\) | \(a_f\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 19,214,386,560 | 16 | 1,855,143,360 | 96 | 65,802,240 |
| 3 | 2,632,089,600 | 17 | 174,787,200 | 192 | 1,285,200 |
| 4 | 11,316,940,800 | 28 | 1,128,038,400 | 256 | 1,285,455 |
| 5 | 5,428,684,800 | 32 | 329,011,200 | 336 | 3,655,680 |
| 7 | 3,684,925,440 | 48 | 92,534,400 | 448 | 3,855,600 |
| 9 | 400,982,400 | 57 | 620,160 | 1,280 | 80,325 |
| 12 | 779,878,400 | 64 | 15,422,400 | 5,376 | 5,355 |
| 13 | 171,085,824 | 80 | 77,112,000 | 69,888 | 1 |

The coset action was constructed as the orbit of the toral Chevalley basis element \(h_{e_4}\) in the 52-dimensional adjoint module over \(\mathbf F_2\). Its orbit had size \(69{,}888=|G|/|H|\). The stabilizer count enumerated eight-dimensional rational canonical forms **together with their invariant nondegenerate alternating forms**; it did not assume that a Jordan form determines a symplectic class.

The histogram sums to \(|H|=47{,}377{,}612{,}800\). For each \(f>0\), counting pairs of an element and one of its fixed cosets gives exactly \(69{,}888\,a_f/f\) ambient elements with \(f\) fixed cosets. Summing gives **1,735,773,365,145,600 elements fixing at least one coset**; subtracting from \(|G|\) gives \(D\) above.

The stored fusion was unavailable. A separate search distinguished 29 missed ambient classes, short of independently verifying the published 33. The exact element count does not depend on that search. This rules out the proposed action, not the possibility of a counterexample elsewhere.
