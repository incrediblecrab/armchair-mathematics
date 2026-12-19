**No counterexample identified.** The strongest lead I know is for the first family: the parity obstruction gives **two** powers of \(1-t\) in the reduced numerator, not just one. That lowers the degree of every proposed interior-ray polynomial by a further order. It does not determine its sign.

1. **Odd rows versus even parts: use Macdonald cumulants.** Put \(H_\lambda=J_\lambda[X/(1-t);q,t]\). By Hall duality, the numerator for the proposed denominator \((1-t)^{n-\ell(\mu)}\) is
   \[
   R(q,t)=\frac{b_\mu(t)}{(1-t)^{\ell(\mu)}}\langle H_\lambda,P_\mu(t)\rangle.
   \]
   At \(t=1\), every \(h\)-monomial in \(H_\lambda\) has at least **four odd indices**: it comes from four row factors, each of odd total degree. For the first derivative, use **Dołęga’s strong factorization theorem for Macdonald polynomials**. Concretely, Macdonald conjugation gives \(H_\lambda=\omega J_{\lambda'}[X/(1-q);t,q]\), and \(\lambda'\) is the componentwise sum of the four columns \((1^{\lambda_i})\). A cumulant on \(s\) columns is divisible by \((t-1)^{s-1}\). Thus a first-order term can couple at most one pair of columns; at least two untouched odd row factors remain. In particular, \(\partial_t H_\lambda|_{t=1}\) has no all-even \(h\)-monomial.
   
   On the other side, \(P_\mu(1)=m_\mu\), and \(\partial_tP_\mu|_{t=1}\) has monomial support with **at most two odd parts**. This follows directly from Hall–Littlewood symmetrization: differentiating the product selects one variable pair, and pairing permutations that exchange those two variables clears its divided difference without changing any other exponent. Since \(h_\alpha\) and \(m_\beta\) are Hall-dual, both terms in the derivative of the pairing vanish. Hence \((1-t)^2\mid R(q,t)\) for all three proposed pairs. An exact implementation check is \(\sum_bR_{ab}=\sum_b bR_{ab}=0\) **for each \(a\)**. Divide out the two factors before root isolation: the ray degree bound becomes \(m-3\), rather than \(m-1\).

2. **Interlacing crossover: use four-variable branching as an independent certificate.** Macdonald’s *Symmetric Functions and Hall Polynomials*, Chapter VI, gives both the branching rule and the finite-variable scalar product. At the Whittaker specialization, the weight for an interlacing step \(\alpha\succ\beta\) is \(\prod_i{\alpha_i-\alpha_{i+1}\brack\alpha_i-\beta_i}_t\), with missing parts zero. This implements the change at \(e=0\) without presuming that the same middle weights occur on both sides. A check independent of constant-term division is to expand \(W_{\mu'}\) by **descending monomial-triangular elimination** in the \(P_\rho(t,t^k)\) basis. Only \(\lambda'\le\rho\le\mu'\) of length at most four can affect the requested entry. Multiply that entry by \(\prod_{s\in\lambda}[k a(s)+\ell(s)+1]_t\) before examining signs; it is this polynomial, not the constant-term numerator, that tests the original arrow.

3. **Mixed near-column target: only a cubic denominator remains.** Macdonald’s vertical Pieri rule (Chapter III) and skew branching and evaluation formulas (Chapter VI) suffice. For each of the six elementary products, the exact pairing is
   \[
   \langle H_\lambda,e_{n-j}e_\eta\rangle
   =\sum_{\substack{\nu\subseteq\lambda\\|\nu|=n-j}}
     q^{n(\nu')}\frac{c_\lambda(q,t)}{c_\nu(q,t)}
     \left\langle P_{\lambda/\nu}[X/(1-t);q,t],e_\eta\right\rangle ,
   \qquad J_\rho=c_\rho P_\rho .
   \]
   The ratio \(c_\lambda/c_\nu\) is essential when using monic skew branching. If \(S(q,t)\) is the sum of these six pairings weighted by the inverse-Pieri coefficients for \(P_\mu\), then the polynomial to scan is exactly
   \[
   [n-5]_t!\,\frac{S(t^k,t)}{(1-t)^3}.
   \]
   Indeed, \(\mu=(3,2,1^{n-5})\) has \(b_\mu=(1-t)^2(t;t)_{n-5}\). This lets the computation combine the six signed terms **before** normalization and check exact cubic division. A useful control for the same routine is the pure column: it must return \(C_{\lambda,(1^n)}(k)=[n]_t!\,t^{k n(\lambda')}\).

These are reductions and controls, not sign computations for the proposed cases. I do not have a negative coefficient or an all-\(k\) sign exclusion for any of the proposed rays.
