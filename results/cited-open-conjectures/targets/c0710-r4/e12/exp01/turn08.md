REPORT:

**The 19-adic certificate excludes \(S=\{0,1,12,22,51,53\}\) at every height.** No integer arithmetic progression with nonzero difference has squares at all six indices, or at any affine copy of them. This rules out candidate masks; it does not produce a counterexample or settle \(Q(N)=Q(N;24,1)\).

**Rank certificate.** Put \(L=713592\). The substitution \((X,Y)=(L/x,L^2y/x^3)\) takes \(y^2=\prod_{s\in S}(x+s)\) to the odd model with roots \(e_i=-L/s\) for \(s=1,12,22,51,53\), in that order. Split 2-descent gave 48 binary columns and the following cumulative constraint ranks:
```text
place   ∞  2   3   5   7  11  13  17  29  31  41  53
rank    2  8  12  16  20  24  28  32  36  40  43  43
```
An independent Hilbert-symbol calculation reproduced rank 43 using the branch-point classes, \(D=[(0,L^2)-\infty]\), and local points with \(X=e_0+3,e_0-1,e_0+3,e_0+6\) at \(2,13,17,31\), respectively. Four branch-point classes and \(D\) have independent global Kummer images. Thus the 2-Selmer dimension is exactly five; rational 2-torsion has dimension four, giving Jacobian rank one.

**19-adic certificate.** Direct computation of \(4D\) and \(62D\) gave the following Mumford pairs modulo \(19^3\), coefficients in ascending order:
```text
 4D  ((1796,   42, 1), (422, 5820))
62D  ((5653, 5742, 1), (384, 6827))
```
They agree modulo 19. The traced integrals of \(dX/Y,X\,dX/Y\) between them were \((I,J)=(2242,3933)\bmod 6859\), with \((I/19,J/19)=(4,17)\bmod19\). Thus \(58D\) has nonzero logarithm, and the annihilating differential is \((x+u)\,dx/y\) with \(u=-LI/J\equiv18\bmod361\).

For integral \(x\), all nonzero hit residues \(x+s\) must have the same quadratic character. Testing both characters at all 19 translates left only \(x=4\bmod19\), with residues \((4,5,16,7,17,0)\). This is the disk of \((-53,0)\). The differential’s coefficient in the parameter \(y\) there is \(2(-53+u)/f'(-53)\equiv11\bmod19\); its coefficients in \(1/x\) at the two infinities are \(-1,+1\). Each is a unit, so the integral based at the known rational point has no other zero in its disk. The only finite candidate is therefore \(x=-53\), but the terms at indices 0 and 1 have ratio \(53/52\), whose 53-adic valuation is odd. They cannot both be squares.

**Coverage.** Relative to the reconstructed filters, the upgrade newly excludes **2,834 distinct 13-index masks** in \([0,56]\): **2,825** with fewer than ten benchmark hits and **9** with exactly ten. Both prior pool digests reproduced; the high-overlap survivor count falls from 35,591 to **35,582**. The new masks have sorted little-endian `uint64` SHA-256 `50a46f774413f7b249419c4fdf4a8ae81defc17812327cfe1581c4201329f51f`. Imposing the reported \(Q(54)=12\) leaves **2,010** new exclusions, representing **335** shapes up to translation and reflection, all of minimal length 55. Overlap with the full historical sieve remains unmeasured.
