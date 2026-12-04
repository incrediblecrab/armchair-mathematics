REPORT:

**No counterexample was found. The maximum compatible gain is exactly zero for every mask in the reconstructed \(m=4\) shortlist.** With pivot shift \(0\) and satellite shifts \(1,5,9,13,17,21,25\) in \(\mathbb Z/28\), the relaxed three-of-seven rule had positive gain for exactly 784 labelled masks. These form 14 orbits when the satellite coset is marked, but only 10 under all affine maps \(x\mapsto ux+t\). The 784 masks are **exactly** the affine images of the proved CRT targets: the labelled symmetric difference was empty. No unmatched mask remained for min-cut branching.

| Canonical \(B\) masks (hex; bit \(x\) denotes residue \(x\)) | Exact maximum \(\lvert\mathcal F\rvert\) |
|---|---:|
| `1111113`, `1111115` | 1,048,576 |
| `1111133`, `1111155` | 524,288 |
| `3333337`, `5555557` | 8,192 |
| `3333377`, `5555577` | 4,096 |
| `777777f` | 64 |
| `77777ff` | 32 |

The relaxed gains ranged from **4 to 573,440**, but none survived compatibility. The unrestricted certificate uses the four residue classes modulo 4 as rows. Each target has \(f\) full rows and \(p\in\{1,2\}\) points in one partial row. If every family member has more than \(f\) full rows, the counting bounds for \(f=1,2,3\) are respectively \(97{,}283,\ 509,\ 1\), all below the corresponding star. Otherwise, a member with exactly \(f\) full rows forces every member to contain those same rows. On the remaining coordinates, the computation verified a \(2^p\)-element group of bit toggles whose every nonidentity element meets **all 28 translates** of \(B\). Two members in one toggle orbit therefore cannot share a translate. This gives at most \(2^{28-7f-p}\) members, attained by the pivot star.

The hypothesis is ruled out for the reconstructed coset search; satellite cosets \(2\) and \(3\bmod 4\) yielded no unmatched positive masks either. The historical mask list and generator were not supplied, so the computation certifies the reconstruction, not its provenance. It supports the conjecture on these targets without deciding it for arbitrary \(B\).
