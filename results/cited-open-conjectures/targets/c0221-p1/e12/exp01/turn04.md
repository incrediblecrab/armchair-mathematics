REPORT:

No counterexample exists for \(W=S_5\): **every classical diagonal harmonic lifts at formal \(q\), for every number of rows \(\ell\).** The exact computation settled all 791 pairs of row Schur type \(\lambda\) and column Specht type \(\beta\) through degree 10. This verifies the \(S_5\) case of Conjecture 1.1, not the general conjecture.

Exactly 68 blocks had nonzero kernel. The sums of their multiplicities in degrees \(0,\ldots,10\), identical classically and formally, were
\[
1,\ 1,\ 3,\ 7,\ 14,\ 16,\ 15,\ 10,\ 5,\ 2,\ 1.
\]
Only row type \((10)\) paired with column sign survives in degree 10.

The priority sectors had the following nonzero blocks, listed in the indicated row-type order. Each \(R\) is the rank both over \(\mathbb Q\) at zero and over \(\mathbb Q(q)\).

| Degree | Column type | Row types | Source dimensions | \(R\) | Classical pivot minors mod 1009 |
|---|---|---|---|---|---|
| 6 | \((2,2,1)\) | \((6),(5,1),(4,2)\) | \(4,12,14\) | \(3,10,13\) | \(648,484,473\) |
| 7 | \((2,1,1,1)\) | \((7),(6,1),(5,2)\) | \(2,12,14\) | \(1,10,13\) | \(1005,741,240\) |

**Exact certificate.** Each pencil \(A+qC\) retained every positive-\(Y\) coefficient of the substitution map: a substitution from column \(j\) leaving degree \(b_j\) there contributed weight \(1+qb_j\). A classical pivot minor on rows \(I\) and columns \(P\) certified the rank lower bound. For every block not of full column rank, the computation constructed \(\ker A\) over \(\mathbb Q\), closed it under \(T=-\iota_P A[I,P]^{-1}C[I,:]\), and verified \(ATv=-Cv\) exactly on a basis of that span. Consequently \((I-qT)^{-1}v\) is a formal harmonic specializing to each classical kernel vector \(v\). The rank equalities therefore do not rely on sampled values of \(q\).

The degree cutoff makes the exclusion exhaustive: the polarized relations \(h_i(z_i,\ldots,z_5)=0\) reduce column \(i\) to degree at most \(i-1\) without changing earlier columns. Thus the classical quotient vanishes above degree \(10\), and specialization rules out formal harmonics there as well.
