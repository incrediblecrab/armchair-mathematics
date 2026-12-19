REPORT:
**No counterexample exists in the proposed family.** For \(k=\operatorname{round}((2-\sqrt2)m)\), the exact margin \(D=P_{m,k}^2-P_{m,k-1}P_{m,k+1}\) was positive in all **517** tested cases: every \(1\le m\le512\) and the powers of two from \(1024\) through \(16384\). This also rules out untested sizes in the family: for \(m\ge128\), rounding gives \(k-1\ge(2-\sqrt2)m-\tfrac32\ge m/2\), so \(k-1\ge64\) and \((k-1)^2\ge15m\). Lemma 3.8 therefore gives \(D>0\).

The computation enumerated permutations for \(m\le8\) and used Lemma 3.7’s exact binomial sums thereafter. For example, at \((m,k)=(51,30)\), the certificate \(W_{30}^2-W_{29}W_{31}\) is exactly  
`3129142413640689133924959327250987069975951487438116716209093656121524734950346956250653835660`.

The scaled curvature \(mC\) decreased at every tested doubling from \(128\) to \(16384\). Its certified interval went from \([5.941142550,5.941142551]\) to \([5.829285969,5.829285970]\), consistent with approach to \(3+2\sqrt2\approx5.828427125\) from above. This is near-equality, not failure; it does not settle other choices of \(k\).
