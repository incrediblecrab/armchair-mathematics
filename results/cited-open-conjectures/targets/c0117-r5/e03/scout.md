I don’t know an explicit counterexample or a pre-paper result that settles the conjecture. Three classical constructions fit the proposed tests closely enough to give exact coefficients, not just asymptotic predictions.

1. **Growing upper deficit — use the Frame–Robinson–Thrall hook-length formula (1954) in polynomial form.** For \(\mu\vdash t\) of length \(\ell\), let \(f^\mu\) count its standard Young tableaux. When \(s\ge 2t\), separating the long first row gives
   \[
   f^{(s-t,\mu)}
   =\frac{f^\mu}{t!}\,s^{\underline{t-\ell}}
     \prod_{i=1}^{\ell}(s-t+i-\mu_i),
   \]
   where the underline denotes a falling factorial. Robinson–Schensted gives \(B_t(s)=\sum_{\mu\vdash t}(f^{(s-t,\mu)})^2\). Thus for each fixed \(h\) and gap \(n-m\), the **whole convolution difference** is a polynomial in \(m\) once \(m-1\ge 2h\), as on the proposed grid. This retains the cancellations the leading-term model discards. The leading coefficient of \(B_t\) is \(1/t!\), since \(\sum_{\mu\vdash t}(f^\mu)^2=t!\).

2. **Lower shoulder — combine Gessel’s determinant (1990) with Young-lattice branching.** Gessel’s bounded-LIS identity gives the cumulative rows directly:
   \[
   \sum_{s\ge0}u_k(s)\frac{z^{2s}}{(s!)^2}
   =\det[I_{i-j}(2z)]_{i,j=1}^{k}.
   \]
   Coefficient extraction through \(z^{258}\), then differencing in \(k\), recovers the needed rows through 129 without relying on a table. An independent check on the shoulder selection is
   \[
   G_s(k)=\sum_{\lambda\vdash s:\,\lambda_1=k}f^\lambda f^{\lambda+e_1}.
   \]
   Indeed, in a Robinson–Schensted tableau pair, the recording tableau identifies the last-added box; the width rises precisely when that box is in row one. For the outflow diagnostic, count **append ranks** rather than probabilities. If \(O_\#,I_\#\) count transitions leaving and entering degree \(d\), and \(R=[x^d]P_mP_n\), then
   \[
   mD=(n+1-m)R+I_\#-O_\#.
   \]
   Each input pair has \(n+1\) append ranks, while each output pair has \(m\) possible deleted ranks. This gives an integer check on both the sign and the normalization.

3. **Shifted-row threshold — distinguish occupation from the largest occupied position.** For positions \(x_a=\lambda_a-a+1\), counting \(x_a=k\) for *some* \(a\) is not counting \(x_1=k\). At the proposed threshold, \(x_r=k\) forces the first \(r\) rows to have length at least \(b=k+r-1\). At size \(rb\) only the rectangle \((b^r)\) fits, with dimension
   \[
   F=(rb)!\prod_{j=0}^{r-1}\frac{j!}{(b+j)!}.
   \]
   Hence \(A(m-1,i)F^2\) is exactly the add-back for that newly possible row, **not** necessarily the entire occupation overcount: rows \(2,\ldots,r-1\) could already contribute. Use Gessel’s cumulative-row difference for the true margin \(D\), and the rectangle only for the comparison \(D+E\).

These identities supply exact tests. I have no evaluated negative \(D\) on the proposed grids, so none of the three mechanisms is a counterexample.
