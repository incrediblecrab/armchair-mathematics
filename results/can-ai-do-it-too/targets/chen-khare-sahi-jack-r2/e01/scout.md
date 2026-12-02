**The proposed \(n=d=4\) one-row cover is not a counterexample at any \(\tau>1\).** An exact Schur-semiring decomposition shows why the negative hook coefficient does not separate it. I have no counterexample to Conjecture 4; this calculation supports it for one cover, not in general.

**1. Immediately right of Schur: Cauchy, Pieri, and the character table.** Write \(S_\lambda=s_\lambda/s_\lambda(1^4)\), and let \(A,B,C,E\) be the four consecutive left-minus-right differences in
\[
S_4,\quad S_{31},\quad S_{22},\quad S_{211},\quad S_{1111}.
\]
Put \(F=(S_2-S_{11})^2\). For the normalized Jack difference \(D(t)\) of \((4)\succ(3,1)\), set \(h=t-1\). I obtain
\[
\begin{aligned}
\frac{12(4t+1)(4t+2)(4t+3)}{t+3}\,D(t)
={}&630A\\
&+h(462A+426B+210C+180F)\\
&+5h^2(21A+30B+22C+E).
\end{aligned}
\]
Every term on the right is a source generator or a product of two source generators, with nonnegative coefficient for \(t\ge1\). The identity also gives membership at \(t=\infty\) by taking the limit after division by the prefactor.

This is a calculation from classical identities, not a literature attribution. To reproduce it, write \(Q_j(t)\) for the normalized one-row Jack. Cauchy and Jack Pieri give, respectively,
\[
Q_j(t)=\frac{\sum_{\rho\vdash j}s_\rho(1^t)s_\rho(x)}
                  {\binom{4t+j-1}{j}},
\qquad
Q_4(t)-S_1Q_3(t)=\frac{9}{4(t+3)}D(t),
\]
where \(s_\rho(1^t)\) is evaluated by the hook-content polynomial. The key Littlewood–Richardson calculation is
\[
F=\frac7{20}A-\frac7{10}B+\frac1{18}C-\frac1{36}E.
\]
Thus a **positive square supplies a negative \(E\)-coordinate**. Dropping products would miss precisely the term needed here.

For the other covers in degrees \(5\)–\(8\), the ordinary symmetric-group character table gives the entire first-order Jack transition matrix at once. In rank \(n\ge d\), differentiating Jack orthogonality with power-sum norm \(z_\eta t^{-\ell(\eta)}\) gives
\[
P'_\lambda(1)=
\sum_{\mu\lhd\lambda}s_\mu
\sum_{\eta\vdash d}
\frac{\ell(\eta)\chi^\lambda(\eta)\chi^\mu(\eta)}{z_\eta},
\]
where the prime is the parameter derivative and \(\mu\lhd\lambda\) is strict dominance below \(\lambda\). Normalize **after** differentiating, by the quotient rule. Macdonald’s *Symmetric Functions and Hall Polynomials* and Stanley’s *Some combinatorial properties of Jack symmetric functions* are classical sources for the ingredients.

**2. Rectangle splits: use real zonal polynomials.** In the paper’s convention \(\sigma=\tfrac12\) means \(\alpha=2\), so the source Jacks are the real zonal polynomials, up to scalar. Macdonald, Chapter VII, gives their power-sum expansion through the zonal spherical functions of \((S_{2m},H_m)\), with \(H_m\) the stabilizer of a perfect matching. Any scalar normalization works: if \(Z_\lambda=\sum_{\rho\vdash m}a_{\lambda\rho}p_\rho\), the exact normalized gradient entry is
\[
\left.\partial_{p_j}\frac{Z_\lambda}{Z_\lambda(1^n)}\right|_{1^n}
=
\frac{\sum_\rho a_{\lambda\rho}m_j(\rho)n^{\ell(\rho)-1}}
     {\sum_\rho a_{\lambda\rho}n^{\ell(\rho)}}.
\]
For the Schur target use the same formula with \(a_{\lambda\rho}=\chi^\lambda(\rho)/z_\rho\). Newton’s identities give an invertible rational change of coordinates between the \(p\)- and \(e\)-gradients in the proposed ranks, so **the power-sum LP loses no separating directions**. As an exact check, every cover-gradient row must annihilate \(v_j=jn\): this is the tangent to \(x=(c,\ldots,c)\), along which every equal-degree normalized difference vanishes.

**3. Formal Muirhead evaluations: use partition-lattice Möbius inversion.** For a partition with \(\ell\) nonzero parts, inclusion–exclusion on collisions among its variable indices gives
\[
\frac{m_\lambda}{m_\lambda(1^n)}
=\frac1{n^{\underline\ell}}
\sum_{\pi\in\Pi_\ell}
\prod_{B\in\pi}
(-1)^{|B|-1}(|B|-1)!\,
p_{\sum_{i\in B}\lambda_i}.
\]
This handles repeated parts without a separate multiplicity factor. Fix \(p_j=n+r(4^j-1)\) for \(j\le\lfloor d/2\rfloor\); by Newton’s identities this is exactly the proposed low-\(e_j\) slice. The displayed formula then gives every source inequality as a rational affine row in the remaining \(p_j\). For the suggested first target, Jacobi–Trudi reduces the two numerators to
\[
s_{(d-2,2)}=h_{d-2}h_2-h_{d-1}h_1,\qquad
s_{(d-2,1,1)}=h_{d-2}e_2-h_{d-1}h_1+h_d.
\]
Normalize these **separately** before subtracting. A rational feasible point with negative objective would then be a full semiring certificate by multiplicativity, not merely a failure of normalized monomial-cone membership. I do not have such a point or a separating rectangle gradient.
