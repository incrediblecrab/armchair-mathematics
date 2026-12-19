REPORT:

**No counterexample to Wilson’s conjecture was found. The sorting identity is true for every partition and every \(d\ge1\).** It reduces the search to the proposed representatives without changing any Laurent coefficient’s sign. All **192,542** Schur coordinates tested just below the larger representatives were nonzero and had no negative Laurent coefficient.

**Exact computation.** For \(1\le n\le10\) and \(1\le d\le2n\), I computed the generic integral-form Schur coefficients before substituting \(t=q^{-d}\). Of 64,588 specialized coordinates, 28,939 were nonzero. Sorting changed the input partition in 233 full-vector comparisons; all 6,685 coordinates in those comparisons agreed after the prescribed shift. An independent filling computation using Haglund–Wilson’s (13) gave the same results through \(n=7\).

For \(23\le n\le30\), the search covered every representative \(\nu\) of width at least five and length at least four, and every dominated \(\lambda\) with \(1\le n(\lambda)-n(\nu)\le5\).

| \(d\) | Representatives | Coordinates tested | Zero | With a negative coefficient |
|---:|---:|---:|---:|---:|
| 1 | 458 | 3,488 | 0 | 0 |
| 2 | 4,094 | 52,899 | 0 | 0 |
| 3 | 8,376 | 136,155 | 0 | 0 |

I used the triangular Macdonald difference-operator recurrence restricted to the dominance interval. Its specialized pivot is \(E_\nu-E_\lambda\), where \(E_\alpha=\sum_i q^{\alpha_i+d(i-1)}\) with common padding. This cannot vanish for \(\lambda<\nu\): equality would make the shifted entries permutations of one another, but the sorted entries of \(\nu\) already minimize every prefix sum. All divisions were exact. Including transfers back to the original partitions, the table certifies **973,562 nonzero Schur coordinates**.

One reproducible benchmark is \(d=1\), \(\nu=(6,5,4,3,2,1,1,1)\), \(\lambda=(5,5,4,3,2,2,1,1)\). Writing \([r]=1+\cdots+q^{r-1}\), the exact result is
\[
C_1(\nu,\lambda)=q^{-40}[2]^3[3]^6
(1+15q+65q^2+106q^3+65q^4+15q^5+q^6).
\]
The partition \(\mu=(8,5,4,3,2,1)\) sorts to this \(\nu\), so its coefficient is the same product with \(q^{-27}\) in place of \(q^{-40}\).

**Why sorting preserves the full vector.** The sorted endpoints \(b_i\) satisfy \(b_i\ge d(i-1)\). Their successive gaps are at most \(d\), including the gap to the appended maximum \(dn\): the original endpoint sequence ends there and can rise by at most \(d\) at each step. Thus \(\nu_i=b_i-d(i-1)\) is a partition of \(n\) with row gaps at most \(d\).

Set \(t=q^d\), \(B_\alpha=\sum_{(i,j)\in\alpha}q^{j-1}t^{i-1}\), \(D_\alpha=(1-q)(1-t)B_\alpha-1\), and \(T_\alpha(u)=\prod_{(i,j)\in\alpha}(1-uq^{j-1}t^{i-1})\). The endpoint identity in the hypothesis gives \(B_\mu=B_\nu\), hence \(D_\mu=D_\nu\) and \(T_\mu=T_\nu\). Modified Macdonald evaluation reciprocity says
\[
\frac{\widetilde H_\alpha[1+uD_\rho]}{T_\alpha(u)}
=\frac{\widetilde H_\rho[1+uD_\alpha]}{T_\rho(u)}.
\]
With \(u\) indeterminate, this gives **polynomial** equality of the evaluations for \(\alpha=\mu,\nu\), for every probe \(\rho\). Only now set \(u=t^{-n}\), so no division by a vanishing specialized factor is needed. For \(\ell(\rho)\le n\), the probe alphabet becomes
\[
1+t^{-n}D_\rho
=t^{-n}(t-1)\sum_{i=1}^{n}t^{i-1}q^{\rho_i}.
\]
These probes separate degree-\(n\) symmetric functions. Indeed, the tuples \((q^{\rho_1},\ldots,q^{\rho_n})\) are Zariski dense over \(\mathbb Q(q)\): fix the tail and vary \(\rho_1\) through infinitely many integers, then repeat for each remaining coordinate. The coordinate scalings are nonzero, the plethystic multiplier sends \(p_r\) to \(t^{-nr}(t^r-1)p_r\) invertibly, and \(n\) variables suffice in degree \(n\).

Consequently \(\widetilde H_\mu=\widetilde H_\nu\) at \((q,q^d)\). Equation (2.2) then gives exactly
\[
q^{d n(\mu)}C_d(\mu,\lambda)=q^{d n(\nu)}C_d(\nu,\lambda)
\quad\text{for every }\lambda.
\]
This proves the reduction, not positivity for all representatives. The coefficient evidence favors Wilson’s conjecture.
