REPORT:

All **968 residue-class sums were strictly positive**. The proposed filter found no counterexample in any of the 242 tested \(x\)-layers.

| \(r\) | \(s\) | \(k\) range | Positive sums | Largest relative deviation from \(F_k(1)/4\) |
|---:|---:|:---:|---:|:---:|
| 8 | 9 | 48–88 | 164 | \((2^{-27},2^{-26}]\) |
| 8 | 17 | 70–130 | 244 | \((2^{-36},2^{-35}]\) |
| 10 | 9 | 67–123 | 228 | \((2^{-41},2^{-40}]\) |
| 10 | 17 | 94–176 | 332 | \((2^{-52},2^{-51}]\) |

I computed the determinants from (8.1) at \(b=1,-1,i\), used conjugation for \(b=-i\), and interpolated exactly in \(x\). Each interpolation matched a direct determinant at an unused node. For \(r=8,s=9\), the smallest tested sum occurred at \(k=88,\ h=0\). With \(M\) the minor on rows \(0,\ldots,7\) and columns \(9,11,\ldots,23\), its exact value was
\[
\sum_{\substack{0\le p\le68\\p\equiv0\pmod4}}
[x^{88}a^{68-p}b^p]M
=333417802775457214958921758718605366470997637208281118079043383826058098805159803718624631488091622855862648832.
\]

The four classes stayed close to equal shares, so the negative-residue hypothesis is ruled out for these minors and layers. This is consistent with joint positivity, but a positive class sum can conceal a negative individual coefficient. The joint assertion in Conjecture 8.1 remains unresolved.
