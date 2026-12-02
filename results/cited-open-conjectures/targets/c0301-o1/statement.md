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

Added by a person after reading the original, M. Primc, arXiv:2301.12484, quoted from rendered pages 3–4. The statement above is the explicit product formula in which Kanade, Russell, Tsuchioka and Warnaar (arXiv:2404.03851v2, rendered page 22) restate Primc's conjecture. They add right after it: "Primc does not actually state what the product on the right should be. His conjecture simply is that the generating function of partitions in 𝒟_{k_0,…,k_n} such that k_0 + ⋯ + k_n = k can be expressed as an infinite product with modulus 2k + 2n." They also prove the case n = 1 there (page 22). Primc's original reads: "Conjecture 2.1. Let ℓ ≥ 2 and k_0, k_1, …, k_ℓ ∈ ℕ_0, k = k_0 + ⋯ + k_ℓ > 0. Then the generating function for (k_0, k_1, …, k_{ℓ−1}, k_ℓ)^odd-admissible colored partitions can be expresed as an infinite periodic product with modulus 2ℓ + 2k." The admissibility is defined on page 3: "Let k_0, k_1, k_2, k_3 ∈ ℕ_0, k = k_0 + k_1 + k_2 + k_3 > 0. We say that an array of frequencies ℱ is (k_0, k_1, k_2, k_3)^odd-admissible if the extended array of frequencies (2.5) … satisfies the level k difference conditions, that is (2.6) Σ_{m∈𝒵} m ≤ k for all downward paths 𝒵 in ℱ^{(k_0,k_1,k_2,k_3)odd}". This extends to w = 2ℓ − 1 rows with "(k_0, k_1, …, k_{ℓ−1}, k_ℓ)^odd = [k_0, k_1, 0, k_2, 0, k_3, 0, …, 0, k_{ℓ−1}, k_ℓ] for ℓ ≥ 5" (page 4). So the original asserts only the existence of an infinite periodic product of modulus 2ℓ + 2k, for ℓ ≥ 2 and k > 0. The formula above is a stronger, explicit identity, and it also covers n = 1 and k = 0. A coefficient disagreeing with the displayed product refutes Kanade–Russell–Tsuchioka–Warnaar's explicit form, but it does not by itself refute Primc's Conjecture 2.1. That needs to show that the generating function is not any infinite periodic product of modulus 2n + 2k, for some n ≥ 2 and k > 0.
