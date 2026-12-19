**None of the three proposed searches can yield a counterexample.** A divisibility test rules out *every* transposition tiling in degrees \(9,10,21,25\), without assuming coset, checksum, or conjugation symmetry. This supports the conjecture in those degrees; it does not settle it for all \(n\ge4\).

The classical tools are **Young’s rule** and the **transposition character formula**, the latter used by Diaconis and Shahshahani in *Generating a random permutation with random transpositions* (1981). The degree exclusions below are deductions from those tools, not results I attribute to that paper.

Let \(C\) be the transpositions. For a partition \(\mu\vdash n\), let \(S_n\) act on decompositions into **labeled** blocks of sizes \(\mu_i\). A point stabilizer \(K\) has order \(\prod_i\mu_i!\). Write \(P_g\) for the action matrices and \(T=\sum_{t\in C}P_t\). If \(CY\) is a tiling, unique factorization gives the exact integer identity
\[
T\sum_{y\in Y}P_y=\sum_{g\in S_n}P_g=|K|J,
\]
where \(J\) is the all-ones matrix. Since \(TJ=|C|J\), **if \(T\) is invertible, then \(\sum_{y\in Y}P_y=(|K|/|C|)J\)**. Its entries are integers, so \(\binom n2\mid\prod_i\mu_i!\) is necessary.

Invertibility has a short certificate. By Young’s rule, every irreducible constituent is indexed by a partition \(\lambda\) dominating \(\mu\). On that constituent \(T\) acts by the content sum
\[
\kappa(\lambda)=\sum_i\left[\binom{\lambda_i}{2}-(i-1)\lambda_i\right].
\]
Moving a box to a higher row increases its content, so \(\kappa(\lambda)\ge\kappa(\mu)\). Thus each positive entry in the third column certifies invertibility, while the last column certifies failure of divisibility.

| \(n\) | Labeled block sizes \(\mu\) | \(\kappa(\mu)\) | Obstruction |
|---:|---|---:|---|
| 9 | \((5,2,2)\) | 6 | \(3^2\mid36\), but \(3^2\nmid 5!(2!)^2\) |
| 10 | \((4,4,2)\) | 5 | \(5\mid45\), but \(5\nmid(4!)^2\,2!\) |
| 21 | \((6,6,6,3)\) | 21 | \(7\mid210\), but \(7\nmid(6!)^3\,3!\) |
| 25 | \((9,4,4,4,4)\) | 20 | \(5^2\mid300\), but \(5^2\nmid9!(4!)^4\) |

For testing the same ideas in **other degrees**, the classical construction families are also direct matches: \(\mathrm{PGL}(2,q)\) on the projective line gives permutation arrays whose distinct words agree in at most two positions; generalized Reed–Solomon parity checks give the Vandermonde distance guarantee behind the checksum fibers; and the Kramer–Mesner orbit-incidence method gives the marked-orbit reduction, retaining integer multiplicities rather than just adjacency. The divisibility test above can screen a degree before any of those searches.
