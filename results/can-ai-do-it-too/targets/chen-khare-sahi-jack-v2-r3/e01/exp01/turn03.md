REPORT:

**Conjecture 4 is false.** In the requested grid, take \(n=5\), \(\sigma=1\), \(\tau=3/2\), and the dominance cover \(\lambda=(3,3,2)\succ\mu=(3,3,1,1)\). Their partial sums differ only at \(k=3\), where they are \(8\) and \(7\).

Write \(D\) for the conjectured difference and \(S_\nu=s_\nu/s_\nu(\mathbf1_5)\). The exact expansion is
\[
9044D=6825S_{332}-6370S_{3311}-400S_{32111}-65S_{2222}+10S_{22211}.
\]
I computed this by orthogonalizing the degree-eight Schur basis in increasing dominance-compatible order with the Hall form \(\langle p_\rho,p_\rho\rangle=z_\rho(3/2)^{-\ell(\rho)}\), then specializing to five variables and normalizing at \(\mathbf1_5\).

**Separating certificate.** Set \(\beta=(2,2,2,1,1)\) and define the integer row \(L(S_\beta)=0\), \(L(S_\nu)=1\) for every other degree-eight shape. Then
\[
L(D)=-\frac{10}{9044}=-\frac5{4522}<0.
\]
To see why this excludes the **full semiring**, retain only degree-eight summands by homogeneity. Every nonzero generator has a positive lexicographic leading coefficient, and leading widths add under multiplication. Thus no summand of width greater than three can occur: the largest such leading monomial could not cancel. Evaluation at \(\mathbf1_5\) excludes difference-free summands. Since a nonzero difference has leading width at least two, the only possibilities are a single difference or a width-two difference times \(e_k/\binom5k\).

The row \(L\) is nonnegative on single differences because \(\beta\) is dominance-minimal. For the products, the table gives **every** \(L\)-value on consecutive covers of the degree-\((8-k)\) width-at-most-two chain, in descending dominance order. All other differences telescope.

| \(k\) | Exact \(L\)-values |
|---:|:---|
| 1 | \(3/20\) |
| 2 | \(1/450,\ 8/45\) |
| 3 | \(17/600,\ 23/24\) |
| 4 | \(2/45,\ 16/45\) |
| 5 | \(1\) |

To reproduce the table by Schur Pieri, put
\[
w_k(a)=\frac{s_\beta(\mathbf1_5)}{\binom5k\,s_a(\mathbf1_5)}
\,\mathbf1_{\{\beta/a\text{ is a vertical }k\text{-strip}\}}.
\]
The entry for \(a\succ b\) is \(w_k(b)-w_k(a)\). Thus every possible summand has nonnegative \(L\)-value, whereas the target does not.

Across the grid, all 16 designated \((3,2^b,1)\succ(2^{b+2})\) instances already belonged to the single-difference cone. Testing the other covers was decisive: at \((1/2,2)\) all 76 tested covers belonged to that cone; at \((1,3/2)\), 63 belonged to it, one required products, and **12 lay outside the full semiring**.
