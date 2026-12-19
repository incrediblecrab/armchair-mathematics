REPORT:
No counterexample exists among rotation-invariant families for the six parameter pairs tested. The exhaustive search covered all **927 affine classes** of \(D\). No compatible family used more than two nonempty hole orbits.

| \(\lvert D\rvert\) | Affine classes (\(p=17,19\)) | Exact largest family, \(p=17\) | Exact largest family, \(p=19\) | Conjectured benchmark \(2^{\lvert D\rvert}\) |
|---:|---:|---:|---:|---:|
| 7 | 75, 154 | 18 | 20 | 128 |
| 8 | 95, 228 | 35 | 39 | 256 |
| 9 | 95, 280 | 35 | 39 | 512 |

For each \(D\), I retained a hole orbit \(H\) exactly when \(C(H)-C(H)=\mathbb Z_p\), and joined two retained orbits exactly when \(C(H)-C(K)=\mathbb Z_p\). These tests cover every relative rotation. A maximum clique of size \(r\) therefore gives the exact rotation-invariant maximum \(1+pr\), including the empty hole.

The clearest case is **\(p=19,\ |D|=8\)**: a strict excess needs 14 orbits, but no \(D\) had even three that passed the individual test. An example attaining 39 is \(D=\{0,1,2,3,4,5,9,10\}\), \(B=\mathbb Z_{19}\setminus D\). Take the complements of the empty hole, all 19 singletons, and all 19 adjacent pairs. Directly checking all **780** unordered member pairs, including self-pairs, gave a minimum of **one** translate of \(B\) in their intersection. This rules out the proposed construction throughout the tested range; it does not settle the unrestricted conjecture.
