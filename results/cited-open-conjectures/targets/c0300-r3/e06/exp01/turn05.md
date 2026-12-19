REPORT:

No counterexample exists among tight 24-vertex hosts. Up to isomorphism there are **23** triangle-free subcubic planar graphs with \(n=24\) and \(\alpha=9\). For every one, I found eight independent nine-sets covering every vertex exactly three times. Sampling one of the eight uniformly gives marginal \(3/8\) at every vertex, so \(\chi_f=8/3\) exactly.

| Degree-two vertices | 0 | 2 | 4 | 6 | 8 |
|---|---:|---:|---:|---:|---:|
| Connected tight hosts | 1 | 0 | 8 | 5 | 2 |

I enumerated connected hosts by deleting a minimum-degree vertex and its neighbors, enumerating the possible residual components using the proved unweighted bound, and reconstructing all legal attachments. This did not assume the suppressed cubic kernel was simple. As a cross-check, I suppressed and re-expanded the kernels of the nine hosts in the previously missing classes: four order-20 kernels yielded eight tight hosts, no order-22 kernel survived, and one order-24 kernel yielded the cubic host. The seven disconnected cases are six of type \(16+8\) and one of type \(8+8+8\): equality in the componentwise bound forces each component to be tight and its order divisible by eight.

**The uniform distribution on all nine-sets failed on every host**, but that is not a separator. For example, the unique cubic host has graph6 encoding ``W`GO[@_?Y??@CA?@??[?G??CGO?A?O??KC?_?_?O?AO???F``. Among its 264 nine-sets, vertex occurrence counts range from 93 to 105 rather than all equaling 99. An exact balanced certificate is the following eight hexadecimal masks, with bit \(v\) denoting graph6 vertex \(v\):

`891a25 864949 892519 1930c6 749212 6248a6 64c630 12a5c8`

Thus the proposed tight-host obstruction is ruled out at order 24: for every nonnegative weight \(w\), the eight sets have average weight \(3w(V)/8\), so \(8\alpha_w<3w(V)\) is impossible. This supports, but does not prove, the general fractional conjecture.
