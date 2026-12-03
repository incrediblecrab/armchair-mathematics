REPORT:

**The product is optimal at both tested parameters.** The anchored search found exact integer-weight covers with zero uncovered profiles. Thus \(w(18,2,3)=24{,}728/2^{18}\) and \(w(19,2,4)=34{,}936/2^{19}\). Neither case admits a counterexample; this does not settle the conjecture in general.

| \((n,p,q)\) | Self-compatible profiles | Product profiles | Weighted group records | Within-group pairs checked | Total cover weight |
|---|---:|---:|---:|---:|---:|
| \((18,2,3)\) | 26,934 | 10,268 | 19,282 | 41,110 | 24,728 |
| \((19,2,4)\) | 27,148 | 10,302 | 21,646 | 44,310 | 34,936 |

The attaining family in each case requires at least four of coordinates \(1,\ldots,6\) and at most four of \(8,\ldots,n\), with coordinate 7 free. Two members share at least \(4+4-6=2\) first-block coordinates and omit at least \((n-7)-8=q\) last-block coordinates. The exact sizes are \(22\cdot2\cdot562=24{,}728\) and \(22\cdot2\cdot794=34{,}936\).

**Rebuilding the upper-bound certificates.** Encode a profile by \((u,z,v)\): \(u\) counts zeros in the first two coordinates, \(z\) encodes coordinates 3 through 15 with coordinate 3 in bit 0, and \(v\) counts final-block ones. Its multiplicity is \(m=\binom2u\binom qv\), and its ID is \((3z+u)(q+1)+v\). Let \(h_j(z)\) count ones in the lowest \(j\) bits and set \(H=\max_{0\le j\le13}(h_j(z)+h_j(z')-j)\). Two profiles pass exactly when
\[
H\ge u+u',\qquad H+13-|z|-|z'|\ge v+v',
\]
where \(|z|\) is the bit count. Discard profiles failing their self-test. By the shifted-family common-cut reduction, the profiles present in a shifted feasible family must pass pairwise. Such a family can therefore use **at most one profile per incompatible group**.

Initialize residual demands to \(m\). Sort product profiles first, then within each part by increasing incompatible-partner count for \(n=18\), or increasing **sum of incompatible-partner multiplicities** for \(n=19\); break ties by increasing ID. For each product profile, seed a group with it and scan positive-residual outsiders in order, appending each that fails against every current member. Give the group weight equal to its smallest residual demand, subtract that weight from every member, and repeat until the seed is exhausted. At \(n=19\), the unweighted ordering left 128 units uncovered; the multiplicity-weighted ordering covered every demand exactly.

Every within-group pair was independently rechecked with the displayed test. Each profile received exactly its multiplicity in coverage, so total group weight bounds the size of every shifted feasible family, and shifting preserves size. The certificate SHA-256 digests, serializing each record as `(weight, group length, IDs in insertion order)` in little-endian uint32, are:

- \(n=18\): `97cc8349287356797a51a32700e028845f62e5d827f119da94a643063629e6ff`
- \(n=19\): `3f9afbf3d9814162f26d2dcdf95c664e76f8359807082cd252d405e41af3d6a0`

The same bounds also settle the preceding dimensions: adjoining a free coordinate doubles any feasible family, and deleting the free coordinate from each displayed product attains half its size. The exact maxima are therefore **12,364 at \((17,2,3)\)** and **17,468 at \((18,2,4)\)**.
