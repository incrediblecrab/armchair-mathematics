**I don’t know a published counterexample, and none of the three proposed controls gives one.** The Pappus relaxation does give the claimed signed jump of \(-6\), but it also gives a volume jump of \(-18{,}750\) at the same parameters. The finite-geometry control, by contrast, has an independent geometric calculation giving exactly \((V,Q)=(27,60)\). Here \(V=\deg(D^{r-1})\) and \(Q=(-1)^{r-1}\chi_M([L_D^{-1}])\).

1. **Pappus relaxation: use the simplicial degree formula alongside LLPP.** Oxley’s *Matroid Theory* is a source for the Pappus/non-Pappus relaxation; Backman–Eur–Simpson’s *Simplicial generation of Chow rings of matroids* supplies the companion top-intersection test. Only a test with union exactly \(J\) can change. Its rank increases from five to six, so only a test of length five changes. Among five selections from the seven supports \(J,J-e\), the union is \(J\) except when all five selections are the same \(J-e\); every shorter subtest passes because each support has rank at least five. Thus generalized Vandermonde for LLPP and the ordinary multinomial theorem for degree give, respectively,
   \[
   \Delta Q=\binom b5-3\binom u5-3\binom v5,\qquad
   \Delta V=b^5-3u^5-3v^5.
   \]
   Both identities are independent of \(s,w,t\), since none of their supports is contained in \(J\). This gives two exact checks on the scan, including for negative coefficients. Neither identity certifies the **absolute** relaxed score.

2. **\(PG(3,3)\): use the wonderful blowup in characteristic three.** De Concini–Procesi wonderful models and Langer’s work on compactifications of Drinfeld half-spaces over finite fields are useful geometric sources. For \(f_E\), blow up the 40 rational points of \(\mathbf P^3\), then the strict transforms of the 130 rational lines. The divisor has hyperplane coefficient 13, point multiplicity 4, and line multiplicity 1. In \(K_W+D\) the line terms cancel, leaving \(9H-2\sum_P E_P\). Serre duality and the length of a double point therefore give
   \[
   Q=\chi(K_W+D)=\binom{12}{3}-40\binom43=60.
   \]
   This needs no assumption that the double points impose independent conditions on sections. For the cubic, each line contains four blown-up points, so before the line blowup its divisor degree is \(13-4\cdot4=-3\) and its normal bundle degree is \(2-2\cdot4=-6\). Hence \(V=13^3-40\cdot4^3+130(9-6)=27\). The same blowup gives an HRR check for a signed-mixture candidate without using the LLPP rank-test implementation.

3. **Binary–ternary gluing: use Brylawski’s modular construction, not a putative realization.** Brylawski’s *Modular constructions for combinatorial geometries* gives the flat-trace description. For a **flat** with traces \(F_1,F_2\), its rank is \(r_1(F_1)+r_2(F_2)-r_T(F_1\cap T)\). This explains the unmatched pair: for each matched direction the two wing lines glue to a rank-three flat, whereas for the exceptional pair their traces on \(T\) disagree. The deletion on the ternary side does not remove the characteristic obstruction. With \(T\) at infinity, the row and column coordinates form three-element sets \(Y,X\); two parallel diagonals of surviving slope \(m\) give \(mX+c=Y=mX+c'\) with \(c\ne c'\). A nonzero translation stabilizing three field elements forces characteristic three, while the Fano wing forces characteristic two. For this matroid, and for dual non-Pappus, an independent HRR route is the **ambient permutohedral** calculation using the Berget–Eur–Spink–Tseng tautological quotient class \(\mathcal Q_M\): pair the lifted inverse line bundle with \(\lambda_{-1}(\mathcal Q_M^\vee)\) and apply toric HRR. This does not posit a wonderful variety realizing either matroid.

**Exact nefness certificate for all three searches.** Write \(D=z(E)\alpha-\sum_F z(F)x_F\), with \(z(\varnothing)=0\). On each flat interval \([A,B]\), seek rational weights on \(B\setminus A\) satisfying
\[
m(B\setminus A)=z(B)-z(A),\qquad
m(U\setminus A)\ge z(U)-z(A)\quad(A<U<B).
\]
These weights glue on successive intervals of any flag, giving precisely the representatives in Definition 1.1. On a rank-two interval the intermediate differences \(U\setminus A\) partition \(B\setminus A\), so the sum of their lower bounds is the **exact** cut, not just a heuristic. On larger intervals one can average weights over the stabilizer of the interval **and the chosen height profile** without losing feasibility. That reduces certificate size while retaining the \([p,E]\) and \([\varnothing,E]\) tests that a negative cubic score alone cannot settle.
