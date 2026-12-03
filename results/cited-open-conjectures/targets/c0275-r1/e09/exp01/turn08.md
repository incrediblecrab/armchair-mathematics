REPORT:

**No counterexample.** Whole-lattice inversion recovers the exponents of (1) from the central oriented-matroid determinant factors, without assuming (1) on smaller flats. Corollary 7.1 then gives (2) under normal crossing. Independently, the matrix computed from bounded faces of the nonrealizable Pappus test object has exact determinant
\[
\boxed{\det S_q=[11]_t^{26}[8]_t^{16}[6]_t^6[3]_t^{29},\qquad t=q^2.}
\]

**The inversion.** Write \(I=E_0\), \(\widehat K=K\cup\{g\}\), and \(h_K=|\mathcal B(A_K)|\). On \(L(N)\), put \(\bar u(H,K)=(-1)^{\mathrm{rk}K-\mathrm{rk}H}u(H,K)\). The central tope-count formula on each interval gives \(T=|\mu|*\zeta\). Since \(|\mu|=\bar\mu\) and the sign twist preserves convolution,
\[
T^{-1}=\mu*\bar\zeta=\bar T.
\]
Actual covector counts verified this on all 765 intervals of the test object's central contraction and all 7,218 intervals of its homogenization.

Here is the Gram recursion independently of any determinant conjecture. For a feasible tope of \(A_K\), compose all its infinity faces to obtain its largest infinity face \(D\). If \(z(D)=\widehat H\), the topes with this particular largest face are in bijection with the bounded topes of \(A_H\): fill \(D\) with a local tope. A compatible nonzero local infinity face extends to a covector and, composed with \(D\), strictly enlarges \(D\). Conversely, any strict enlargement restricts to such a local infinity face.

Project each bounded local tope vector orthogonally off the local unbounded vectors, then lift with the outside signs of \(D\). The projection exists over \(\mathbb Q(\mathbf b)\), since the unbounded Gram matrix specializes to the identity at \(\mathbf b=0\). Every correction has a strictly smaller infinity zero flat, so the change of basis is unitriangular, including on the unbounded subspace. Crucially, if \(H\nsubseteq H'\), the infinity face of an \(H'\)-vector restricts **nontrivially** to \(\widehat H\). Every tope in that vector therefore restricts to an unbounded local tope of \(A_H\). Factoring out the pairing on coordinates outside \(H\) gives zero against the corrected \(H\)-vector. This proves orthogonality for incomparable flats as well as comparable ones.

The block at \(H\) is consequently \(V((N|K)/H)\) tensored with the bounded local Schur complement. Writing \(R_K=\det V_{U,K}/\det V(A_K)\), Jacobi gives \(R_K=\det((V(A_K)^{-1})^{\mathcal B})\), and the Schur complement has determinant \(R_H^{-1}\). Taking the proper blocks gives exactly
\[
X_K=\prod_{H\le K}R_H^{T(H,K)},\qquad
R_I=\prod_{K\le I}X_K^{T^{-1}(K,I)}.
\]

**Factor-by-factor result.** Put \(f_S=1-b_S^2\). In the central determinant, the factor for a nonempty flat \(L\) of \(O\) has exponent \(\beta(O|L)t(O/L)\), where \(t\) counts central topes. Thus for each \(H<L\), the inverted central numerators contribute to the order of \(f_{L\setminus H}\) exactly
\[
h_H\beta((N|L)/H)
\sum_{K\ge L}T(L,K)T^{-1}(K,I)
=h_H\beta((N|L)/H)\,\mathbf1_{L=I}.
\]
This leaves the infinity numerator of (1).

For a nonempty finite flat \(J\) of \(M\), the central determinant of \(M|\widehat K\) at \(b_g=0\) is \(\det V(A_K)^2\). Hence the denominator order before inversion is \(\beta(M|J)a_J(K)\), where \(a_J(K)=t((M|\widehat K)/J)/2\) for \(J\subseteq K\), and zero otherwise. **This does not require \(J\) to be a flat of \(N\).**

To invert this order, bucket the finite flats \(L\ge J\) by \(\operatorname{cl}_M(L\cup\{g\})=\widehat H\). The sum of \(\mu_M(J,L)\) in that bucket is \(-\mu_M(J,\widehat H)\): summing over buckets up to any \(\widehat K\) is the Möbius identity on \([J,\widehat K]\). Every bucket member has rank exactly one less than \(\widehat H\). Thus, with \(m_H=|\mu_M(J,\widehat H)|\) on the supported flats and zero elsewhere, the unsigned tope count gives \(a_J=m*\zeta\). The same buckets give
\[
\chi_{M/J}(x)=(1-x)\sum_{H\supseteq J}\mu_M(J,\widehat H)
                   x^{\mathrm{rk}_N I-\mathrm{rk}_N H}.
\]
Consequently \((a_J*T^{-1})(I)=(m*\bar\zeta)(I)=\beta(M/J)\), by differentiation at \(1\). The finite signed order is precisely \(-\beta(M|J)\beta(M/J)\). Together these are all factors of (1); coincident supports add with their signs.

**Minor hypotheses.** The bottom infinity flat after contracting \(J\) is \(\operatorname{cl}_N(J)\), not necessarily \(J\). Elements in the difference are parallel to \(g\) in \(M/J\); they are not extra infinity tope choices. Simplifying while retaining \(g\) preserves the pointed face order, boundedness, and characteristic polynomial, so the bounded-tope count \(\beta\) applies (Lam, Proposition 3.5). For the central shelling step one can use the face-filter lemma directly (BLSWZ, Lemma 4.3.11): for intermediate base and chamber, the proper new-face filter is contractible, so its Euler characteristic cancels the chamber term. At equal base the Euler sum includes the empty face; at the antipode only the chamber contributes. Rank zero is the one-tope identity. The signed sums passed for all **2,410,075** ordered local tope pairs tested.

**Exact audit.** The object used the positive \(XYZ\) resolution of the supplied Pappus configuration, 2-summed at \(X\) with alternating \(U_{2,4}\), then lifted by positive dual lex-extension in order \(A,B,C,D,E,F,Y,Z,u,v,w\). It is nonrealizable because it retains the resolved Pappus matroid as a minor: the eight retained incidences force the forbidden \(XYZ\) collinearity in any realization. Every feasible cocircuit of the lift had four independent zeros, verifying normal crossing.

- Across **1,298 pointed intervals**, all 2,711 nonzero inverted factor orders matched. All 519,579 entries of the predicted Gram congruences agreed modulo \(1{,}000{,}003\). Of those intervals, 628 had parallels to \(g\). For example, contracting \(u,v\) makes \(w\) parallel to \(g\); the signed transform of its positive-tope counts was \(12-2(4\cdot2+2\cdot3)+35=19\), exactly its bounded count.
- The full object had 453 feasible and 338 unbounded topes. At successive prime weights \(2,\ldots,31\), direct elimination gave \((\det V_U,\det V)=(964662542,423136006)\pmod{1000000007}\); their quotient \(249651928\) matched the inverted product. Grouped by support size \(1,3,6,8,11\), the signed orders were respectively \(-537,29,6,16,26\).
- The **independent polynomial certificate** used the 115 bounded topes and their bounded-face counts \((228,754,949,537,115)\) in dimensions \(0\) through \(4\). Diagonal conjugation makes each face-matrix entry a polynomial in \(t\) of degree at most four, so the determinant has degree at most 460. Direct determinants agreed with the boxed product at \(t=0,\ldots,460\) modulo each of the 18 consecutive primes below \(2^{30}\). Their product has 540 bits; the Hadamard–Cauchy bound on every integer coefficient of the difference has only 526 bits. This certifies equality over \(\mathbb Z[t]\), not just at the sampled weights.
