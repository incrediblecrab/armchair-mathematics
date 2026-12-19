REPORT:

**No counterexample. The divisor-extraction hypothesis works:** it gives a direct proof of (2) for normal crossing affine oriented matroids, using the oriented-matroid results stated in the paper but not conjecture (1). The key is that interpolation works even when the surviving column restricts to a sign word that is **not** a tope.

**Exact experiment.** The hardest test had 622 feasible topes, 408 unbounded and 214 bounded. Start with the Pappus configuration in the research log, in label order \(A,B,C,D,E,F,X,Y,Z\), and change only the increasing chirotope entry \(XYZ\) from zero to \(+\). Take its positive lexicographic lift by \(k\), add a negative and a positive parallel copy of \(k\), then take another positive lexicographic lift by the affine element \(g\). Here each lift uses the first nonzero height cofactor in increasing label order, normalized by \(\chi'(t,g)=\chi(t)\) for the new element. Every feasible vertex had four independent zeros. The example is nonrealizable: contracting the three-element parallel class \(K\) in \(N=M/g\) recovers the resolved Pappus matroid, whose eight retained incidences force the deleted ninth incidence over \(\mathbb R\).

For this \(K\), the two predicted multiplicities are \(\beta(N/K)=13\) and \(\mu^+((N|K)^*)=2\). At **each** of \(b_J=1,-1\), the central nullity was 13, the lifted rows had rank 26, the unbounded block had nullity 26, its transverse derivative on that kernel had rank 26, and the full affine matrix had nullity zero. These were exact calculations over \(\mathbb F_{1000003}\), with successive prime weights \(2,\ldots,37\) and the first weight adjusted to impose \(b_J=\pm1\). Of 148 surviving columns, 32 required off-tope interpolation.

Across all contributing flats of this example, 12,482 formal central-row coefficient checks passed before weight specialization. The extracted product was
\[
[6]_{q^2}^{24}[9]_{q^2}^{26}[12]_{q^2}^{48},
\]
of degree \(1712=2\cdot4\cdot214\). Independently, the paper’s bounded-common-face definition gave the integer certificate
\[
\det S_2=1365^{24}\,87381^{26}\,5592405^{48}.
\]
Seventy CRT primes sufficed to certify equality by the row Hadamard bound.

**Why the extraction works generally.** Fix a proper cyclic flat \(K\), put \(J=E_0\setminus K\), \(|J|>1\), and work locally at either prime \(1-\sigma b_J\), \(\sigma=\pm1\). Write \(O=N/K\), \(d=\operatorname{rk}O\), and \(C=V(O)\). Any Gram matrix on distinct sign words using only a proper subset of the \(J\)-variables has regular inverse here: its determinant has constant term one and omits at least one variable of \(J\).

1. **Construct the central null rows.** Choose \(e\in J\). For each \(e\)-positive bounded tope \(t\) of the decone of \(O\), form a row \(h_t\) as follows. For each nonzero face \(D\le t\), put \(z=z(D)\); lift the \(t|z\)-row of \(V(O|z)^{-1}\) into the fiber with outside signs \(D\), and sum these rows with sign \((-1)^{d-1-\operatorname{rk}z}\). Multiplication by \(C\) cancels the local inverse. At column \(x\), what remains is \(b_{\operatorname{Sep}(t,x)}\) times the signed face sum over \(z\cap\operatorname{Sep}(t,x)=\varnothing\). This sum is \(1\) at \(x=t\) by Euler, and \(\eta=(-1)^{d-1}\) at \(x=-t\), where only the tope contributes. Otherwise the proper faces in the sum form the contractible face filter of §5.2, applied to \(t,-x\). Grouping its chains by minimum face gives Euler contribution \((-1)^{\operatorname{rk}z-1}\) per proper face, since face intervals are Eulerian. Thus its contribution cancels the tope term. Consequently
   \[
   h_t C=\mathbf e_t+\eta b_J\mathbf e_{-t}.
   \]
   On the chosen divisor, \(h_t-\eta\sigma h_{-t}\) is a null row. These rows remain independent: boundedness makes \(h_t\) supported on the positive half, where multiplication against the bounded positive columns of \(C\) gives the identity. There are \(\beta(O)\) such rows by the bounded-tope count in §2.3. Parallel elements cause no exception: simplification preserves the face poset and beta invariant.

2. **Lift without introducing a pole.** In the local affine matroid on \(K\cup\{g\}\), project each bounded tope \(b\) off the local unbounded topes using their Gram inverse. Its denominator uses only \(K\). Lift that corrected row along every tope of \(O\); denote the resulting row matrix by \(R_b\). All lift indices are globally unbounded because they contain the chosen nonzero infinity face. A column \(q\) with locally unbounded \(q|K\) is killed by projection. Otherwise, any nonzero infinity covector below \(q\) vanishes on \(K\): a nonzero restriction would witness local unboundedness. It therefore gives a covector \(D\) of \(O\) with proper zero flat \(L\subsetneq J\), agreeing with \(q\) off \(L\).

   Index a fiber of columns of \(C\) by \(D\circ v\), for topes \(v\) of \(O|L\). Use interpolation coefficients
   \[
   V(O|L)^{-1}\bigl(b_{\operatorname{Sep}_L(v,q|L)}\bigr)_v .
   \]
   Outside \(L\) the separation factor is constant across the fiber; inside \(L\) multiplication cancels \(V(O|L)\). This reproduces the desired \(J\)-column even when \(q|L\) is not a tope. Hence \(R_bV_U=C A_b\) with \(A_b\) regular at the divisor. Applying the central null rows now gives \(\beta(O)\) null rows per local bounded \(b\). They are jointly independent: on columns lifted from local **bounded** topes, the projection corrections vanish, leaving separate copies of the independent central rows. The number of copies is \(\mu^+((N|K)^*)\) by §2.3 and Lemma 5.3.

3. **Combine before specializing.** The resulting nullity gives order at least \(\lambda_K=\beta(N/K)\mu^+((N|K)^*)\) in \(\det V_U\) at each prime. The full affine determinant is a unit there by Corollary 6.7. Jacobi’s identity transfers the divisibility to \(\det((V^{-1})^{\mathcal B})\), whose only possible denominators are singleton factors \(1-b_i^2\). The primes for different signed complements are distinct, so their powers multiply **before** setting \(b_i=q\). Corollary 6.8 then gives \(\prod_K[|J|]_{q^2}^{\lambda_K}\mid\det S_q\) in \(\mathbb Q[q]\): every \(q\)-number is coprime to the only possible residual denominator \(1-q^2\).

Finally, the degree is forced without assuming (1). Corollary 4.1 applied with each choice of distinguished element shows that the sum of proper-flat weights through an element is independent of that element. Comparing \(i\) with \(g\) and using Lemma 5.4 gives \(w_{\{i\}}=\sum_{K:i\notin K}\lambda_K\). Corollary 4.1 at \(g\) therefore yields
\[
\sum_K (|E_0\setminus K|-1)\lambda_K=r|\mathcal B|.
\]
The extracted divisor is monic of degree \(2r|\mathcal B|\). So is \(\det S_q\): each diagonal entry has leading term \(q^{2r}\), while a nonzero off-diagonal entry at separation distance \(a>0\) has degree at most \(2r-a\) by Corollary 5.6. The quotient is thus one. This proves (2), rather than merely matching its values at the tested divisors.
