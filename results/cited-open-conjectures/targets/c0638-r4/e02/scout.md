**I know of no exact counterexample.** Bóna, Lackner and Sagan reported verification of Chen’s inequality through \(n=50\). That is evidence in favor, but it does not reach any of the three proposed searches. I have not computed a gap in those ranges. Three classical constructions give useful independent checks:

1. **Moving peak: count the flow across a width, not just the reversal.** Write \(f^\lambda\) for the number of standard Young tableaux of shape \(\lambda\), and \(U(n,h)=\sum_{j\le h}P_{n,j}\). The Young-lattice branching rule gives the exact identity
   \[
   (n+1)U(n,h)-U(n+1,h)
   =\sum_{\substack{\lambda\vdash n\\\lambda_1=h}}
      f^\lambda f^{\lambda+e_1},
   \]
   where \(\lambda+e_1\) adds a box to the first row. Indeed, under Plancherel growth the only way to cross from width at most \(h\) to width greater than \(h\) is along one of these edges, and its probability is \(f^\lambda f^{\lambda+e_1}/(n+1)!\). This checks the change between sizes independently of the series recurrence. A crossing is not a negative gap.

2. **Left crossover: use Gessel’s determinant as a fixed-\(n\) check.** Gessel’s 1990 identity gives
   \[
   U(n,j)=(n!)^2[z^n]\det\!\left[I_{a-b}(2\sqrt z)\right]_{a,b=1}^{j}.
   \]
   Direct coefficient extraction at a candidate and its neighbors checks the recurrence and its normalization; the elementary benchmark is \(U(n,2)=\binom{2n}{n}/(n+1)\), **not** \(P_{n,2}\). The Baik–Deift–Johansson limit does not settle this strip: its scaled coordinate \((k-2\sqrt n)/n^{1/6}\) here is \(-\Theta(n^{1/12})\), not fixed.

3. **Tied rows: conjugation makes the proposed split a one-coordinate test.** Pad \(\mu=\lambda'\) to \(j\) parts for \(\lambda_1\le j\), and put \(x_i=\mu_i+j-i\). The hook-length formula gives the exact mass of each shape as
   \[
   (f^\lambda)^2=(n!)^2
   \frac{\prod_{a<b}(x_a-x_b)^2}{\prod_i(x_i!)^2},
   \qquad x_1>\cdots>x_j\ge0,\quad
   \sum_i x_i=n+\binom j2.
   \]
   The last coordinate \(x_j\) is the height of column \(j\). Thus **\(x_j=0\)** counts widths below \(j\), **\(x_j=1\)** gives exactly \(B_j\), and **\(x_j\ge2\)** gives exactly \(A_j\). Summing over \(x_j\ge1\) computes \(P_{n,j}\) directly, without subtracting cumulatives. This gives a second exact route to all three masses if either the crossover search or the mixed-term search flags a candidate.
