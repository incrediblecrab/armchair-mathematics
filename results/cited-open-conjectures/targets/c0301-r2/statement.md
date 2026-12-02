> **Conjecture 4.2 (Primc [38, Conjecture 2.1]).** For \(k\) a nonnegative integer, \(n\) a positive integer and \(k_0,\ldots,k_n\) nonnegative integers such that \(k_0+\cdots+k_n=k\),
> \[
> \sum_{\lambda\in\mathcal D_{k_0,\ldots,k_n}}q^{|\lambda|}
> =
> \frac{(q^{2k+2n};q^{2k+2n})_\infty^{n}}
> {(q^2;q^2)_\infty(q;q)_\infty^{n-1}}
> \prod_{1\leqslant i<j\leqslant n}
> \theta\bigl(q^{\lambda_i-\lambda_j-i+j},q^{\lambda_i+\lambda_j+2n-i-j+1};q^{2k+2n}\bigr),
> \]
> where \(\lambda_i:=k_i+\cdots+k_n\) for \(1\leqslant i\leqslant n\).

- “Let \(\lambda\) be an integer partition, that is, \(\lambda=(\lambda_1,\lambda_2,\ldots)\) is a weakly decreasing sequence of nonnegative integers such that only finitely many \(\lambda_i\) are strictly positive [3].” “If \(|\lambda|:=\lambda_1+\lambda_2+\cdots=N\) then \(\lambda\) is said to be a partition of \(N\), written as \(\lambda\vdash N\).”
- “In their partitions, each part is assigned one of \(n\) possible colours, where the ordering among colours is immaterial.” “Let \(\mathcal P^{(n)}\) denote the set of \(n\)-coloured partitions.”
- “Given a coloured partition \(\lambda\vdash N\), the multiplicity or frequency of parts of size \(i\) and colour \(c\) is denoted by \(f_i^{(c)}=f_i^{(c)}(\lambda)\), so that \(\sum_{i\geqslant1}\sum_{c=1}^n if_i^{(c)}=N\).”
- “(b’) partitions in \(\mathcal P^{(2n-1)}\) in which all parts with an even colour label are odd and all parts with an odd colour label are even (i.e., \(f_i^{(c)}=0\) unless \(c+i\) is odd). In the corresponding frequency arrays for these two sets of coloured partitions the “forbidden” \(f_i^{(c)}\) are omitted rather than represented as zeros.”
- “Similarly, in case (b’), set \(m=2n-1\), \(f_{-1}^{(2c)}:=k_c\) for \(1\leqslant c\leqslant n-1\) and \(f_0^{(2c-1)}:=k_0\delta_{c,1}+k_n\delta_{c,n}\) for \(1\leqslant c\leqslant n\).” “(with \(\delta_{i,j}\) the Kronecker delta)”
- “In order to test some of the conjectures below, we extend the above to \(n=0\) in case (a’) and \(n=1\) in case (b’), both corresponding to one-row frequency arrays. In the case of (b’) the correct labelling of the single left-boundary vertex is given by \(k_0+k_1\).”
- “Then a path on the frequency array of type (a’) (resp. (b’)) is a sequence \(P=(p_1,p_2,\ldots,p_m)=(f_{i_1}^{(1)},f_{i_2}^{(2)},\ldots,f_{i_m}^{(m)})\) such that for all \(1\leqslant c\leqslant m\), \(i_c\geqslant-1\), \(i_c+c\) is even (resp. odd) and \(|i_r-i_{r+1}|=1\). A coloured partition of type (a’) or (b’) is admissible if for all paths on its frequency array
  \[
  \sum_{i=1}^{m}p_i\leqslant k_0+\cdots+k_n.
  \]”
- “To state the further conjectures of CMPP and Primc, we denote the set of all admissible partitions of type (a’) (resp. (b)) by \(\mathcal C_{k_0,\ldots,k_n}\) (resp. \(\mathcal D_{k_0,\ldots,k_n}\)).”
- “where \((a_1,\ldots,a_r;q)_\infty:=\prod_{i=1}^r\prod_{j\geqslant0}(1-a_iq^j)\).”
- “For \(a,a_1,\ldots,a_r\neq0\), let \(\theta(a,q):=(a,q/a;q)_\infty\) be a modified theta function and \(\theta(a_1,\ldots,a_r;q):=\prod_{i=1}^r\theta(a_i;q)\).”
