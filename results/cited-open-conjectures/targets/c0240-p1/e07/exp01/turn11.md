REPORT:

**No counterexample: the exact maximum is 512 for every nine-point complement \(D\) in every cyclic group \(\mathbb Z/n\mathbb Z\), \(n\ge9\).** The family of all subsets of \(D\) attains 512. The search excluded 513 without imposing a cutoff on the ambient modulus. Thus the maximum density in this case is \(512/2^n=2^{-|B|}\). This supports the conjecture but does not settle it for arbitrary \(B\).

The test used the paper’s condition directly: for a hole \(H\), let \(P(H)=\{t:H\subseteq D+t\}\). Two holes are compatible exactly when their placement masks intersect. Holes with the same mask were counted with their full multiplicity. A mask was discarded only if the total remaining weight intersecting it, including itself, was below 513.

| Case | Exact result |
|---|---|
| Small overlaps | With noninvolutory overlaps at most five and involution overlap at most six, the nonprivate upper bound was 484. An isolated pair of overlap-six shifts with \(p\le10\) gave 508. The overlap-eight involution reduction gave at most 512. |
| Exceptional \(p=12\) | Kneser’s reduction places \(D\) in a coset of order 15. Exactly 240 labelled nine-subsets of \(\mathbb Z/15\) had the required profile, in two affine classes. All 240 had direct nonprivate upper bound **466**. |
| Seven equal-step edges | After three-sum refinement, 145 affine models gave 2,635 anchor pools. Only four models survived weight pruning; the XOR certificates below closed all four. |
| Two overlap directions, including an involution | The determinant bound put every zero-dimensional two-sum stratum at generated modulus at most 48. A covering enumeration tested 7,297 affine classes; all 2,268 qualifying pools were eliminated. For positive-dimensional strata, 17 inequivalent lines and one plane required three-sum refinement; all 896 resulting qualifying pools were eliminated. |

The four final certificates are decimal XOR columns in residue order:

| \(n\) | \(D\) | Columns |
|---:|---|---|
| 10 | \(0,\ldots,8\) | `1,2,4,8,16,32,64,128,256,511` |
| 11 | \(0,\ldots,8\) | `1,2,4,8,16,32,64,128,256,501,347` |
| 15 | \(0,1,3,4,6,7,9,10,12\) | `1,2,408,4,8,173,16,32,234,64,128,423,256,430,242` |
| 20 | \(0,1,4,5,8,9,12,13,16\) | `1,2,60,63,4,8,420,427,16,32,95,223,64,128,386,30,256,238,109,205` |

On each of the 56 translates in these four models, the 512 subset XORs were exactly \(0,\ldots,511\), verified by enumerating all 28,672 values. Distinct compatible holes lie in a common translate, so they receive different XORs. That rules out a 513th hole even in the four cases where pruning alone was inconclusive.
