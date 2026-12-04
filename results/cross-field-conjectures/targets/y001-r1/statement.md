> **Conjecture 11.1.** \(V_n = G^2 - 1\) for item 7 and \(V_n = g_{25}(\delta)\) for item 25 in every dimension;

- **Matrix and density conventions (§3.1; Theorem B):** “On \(M_n=M_n(\mathbb C)\) we use the usual trace \(\operatorname{Tr}\) in place of \(\tau\)” … “and \(\varphi=\varphi_\rho=\operatorname{Tr}(\rho\,\cdot)\) with \(\rho\ge0\)”; “unless stated otherwise \(\rho>0\), i.e. \(\delta<1\).” “Let \(n\ge2\) and \(\delta=\operatorname{OMC}(\rho)\) for densities \(\rho\) in \(M_n\).”

- **Item 7 (§3.1; Table 3):** “\(A,B\ge0\) unless said otherwise”
  
  > | inequality \(L\le R\) | variables | \(N\) | source |
  > |---|---|---|---|
  > | \(7\quad\varphi((B^{1/2}AB^{1/2})^2)\le\varphi(BA^2B)\) | \(A,B\) | \(R\) | [14, Lemma 2]; item 38 with \((r,q)=(2,1)\) |

- **Violation envelope (§1.3; §5):** “\(V_n(\delta)=\sup\left\{\dfrac{L-R}{N}:\rho\ge0\text{ in }M_n,\ \operatorname{OMC}(\rho)=\delta,\ \text{all operator variables free}\right\}\)” “mostly \(N=R\), and then \((L-R)/N=L/R-1\)” “All suprema are over tuples for which the denominator is nonzero.”

- **Michelson contrast (§1.2):** “\(\displaystyle \delta=\operatorname{OMC}(\rho)=\frac{\lambda_{\max}(\rho)-\lambda_{\min}(\rho)}{\lambda_{\max}(\rho)+\lambda_{\min}(\rho)}=\frac{\kappa(\rho)-1}{\kappa(\rho)+1}\in[0,1]\)”

- **Kantorovich constant (§5):** “where \(a\ge b>0\) are the extreme eigenvalues of \(\rho\) and
  \[
  \kappa=\frac ab=\frac{1+\delta}{1-\delta},\qquad
  G=\frac{a+b}{2\sqrt{ab}}=\frac1{\sqrt{1-\delta^2}}=\sec\psi,\qquad
  \psi=\arcsin\delta.
  \]”


Added by a person on December 4, 2026, after reading the statement on the rendered page (arXiv:2610.34388v1, PDF p. 57, Conjecture 11.1; Table 3 and Sections 3.4 to 3.6, PDF pp. 10 and 11; Proposition 5.53, PDF p. 36). The statement tested here is the clause for item 7 only, and only its upper half: Proposition 5.53 proves G² − 1 ≤ V_n ≤ κ − 1 for item 7, and says the value G² of the quotient is approached by an explicit family, so the clause claims that the quotient never exceeds G². Item 7 is φ((B^{1/2}AB^{1/2})²) ≤ φ(BA²B) with A, B ≥ 0 (positive semidefinite), φ = Tr(ρ ·), and the normalisation N = R, so V(ρ) is the supremum of L/R minus 1. Precisely: for every n ≥ 2, every positive definite ρ ∈ M_n(ℂ) with largest and smallest eigenvalues a ≥ b > 0, and all positive semidefinite A, B ∈ M_n(ℂ) with Tr(ρBA²B) ≠ 0, Tr(ρ(B^{1/2}AB^{1/2})²) ≤ G² · Tr(ρBA²B), where G² = (a + b)²/(4ab) = 1/(1 − δ²) and δ = OMC(ρ) = (a − b)/(a + b); B^{1/2} is the positive semidefinite square root. ρ need not have trace one, since the quotient is unchanged when ρ is scaled. A counterexample is one explicit n, ρ, A and B for which the left side is strictly greater than G² times the right side, both sides computed exactly. The clause for item 25 and the other clauses of Conjecture 11.1 are not part of the statement tested here.
