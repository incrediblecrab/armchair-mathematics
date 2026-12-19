REPORT:

**No counterexample.** At \(s=37\), none of the 576 proposed seeds generated an internally valid 666-member family. Of the 147 seeds without 1- or 2-cycles, not one agreed exactly once with every nonidentity translation conjugate.

| Polynomial \(P\) | \(d\) | Seeds tested | No short cycles | Best translation score (of 36) | Best internal score (of 664) |
|---|---:|---:|---:|---:|---:|
| \(x^5\) | 1 | 144 | 35 | 6 | 276 |
| \(x^5\) | 2 | 144 | 44 | 6 | 276 |
| \((x^5+1)^5\) | 1 | 144 | 36 | 24 | 274 |
| \((x^5+1)^5\) | 2 | 144 | 32 | 26 | 270 |

**Exact exclusion certificate.** Put \(m=a^{-1}\). For each shift \(c\), enumerate the 37 residues \(z\) and count
\[
N_c(m)=\#\{z\in\mathbb F_{37}:P(z+c)-P(z)=mc\}.
\]
The agreement count with the translation conjugate is this count after deleting roots with \(z=d+b\) or \(z+c=d+b\). There is no agreement at infinity. For \(c\ne0\) the conjugate is neither the seed nor its inverse: its image and preimage of infinity are \(c,d+c\), rather than \(0,d\) or \(d,0\). Thus exactly one agreement requires \(1\le N_c(m)\le3\).

Starting with all 36 nonzero \(m\) and retaining only those meeting that necessary condition gives:

| \(P\) | Successive shifts \(c\) | Remaining multiplier counts | Multipliers just before the last shift |
|---|---|---|---|
| \(x^5\) | \(1,2,5\) | \(11,4,0\) | \(4,11,28,33\) |
| \((x^5+1)^5\) | \(6,7,11,12\) | \(21,12,5,0\) | \(4,7,13,21,35\) |

The composed polynomial did better on translations, but four shifts exclude it regardless of \(b\) or the puncture location. Both proposed seed forms are therefore ruled out; this does not exclude other order-37 families or settle Payne’s conjecture.
