**The proposed \(K_5\) test at \(k=5\) cannot give a counterexample.** In fact, the entire \(q^5\) coefficient is effective for both switching graphs, where \(q=t^{1/4}\). I don’t know a pre-paper result that settles the general effectiveness question. The references below are older tools; the family-specific deductions are from the supplied definitions.

**1. Switching on cuts: use permutation orbits before computing fixed-point counts.** Write \(L(m)=\mathbb C[mP\cap M]\) and \(V=\widetilde M_{\mathbb C}\). Since \(P\) is a \(0/1\) polytope, its only lattice points are its cut vectors. The stabilizer of the empty cut is \(B\), so \(L(1)=\mathbb C[G/B]\). Consequently the exact subtraction at degree five is
\[
[q^5]h_4^*=L(5)-\operatorname{Ind}_B^G(V|_B).
\]

Here are four **free \(G\)-orbits** in \(5P\cap M\): take the points \(\lambda\delta(S)\) for \(\lambda\in\{1,2\}\) and \(S\in\{\{0\},B\setminus\{0\}\}\). All their spoke coordinates are at most two. A nonzero switch sends at least one spoke coordinate to at least three, so only a translation can identify two representatives. Translations preserve the number and value of nonzero spokes, and the translation stabilizer of a singleton or its complement is trivial. The four orbits are therefore distinct and free. The orbit of the zero vector supplies a further copy of \(\mathbb C[G/B]\).

This suffices for **every** irrep. On restriction to \(B\), \(V\) consists of the height line, one regular spoke orbit, and one rim-edge orbit \(B/\langle d\rangle\) per direction \(d\in D\). Each rim permutation module embeds in \(\mathbb C[B]\). As \(|D|\le3\), induction gives
\[
\operatorname{Ind}_B^G(V|_B)
\ \hookrightarrow\ \mathbb C[G/B]\oplus4\mathbb C[G]
\ \hookrightarrow\ L(5).
\]
In particular, the targeted one-dimensional character already occurs at least four times in \(L(5)\), against a subtraction of two.

For higher degrees, two relevant sources are Barahona–Mahjoub, *On the cut polytope*, and Deza–Laurent, *Geometry of Cuts and Metrics*. The \(K_5\)-minor-free cycle-inequality description applies to the wheel, **not** to \(K_5\). For either graph, De Simone’s cut/Boolean-quadric correspondence gives useful integral coordinates: keep the spokes and replace each rim coordinate \(u_{xy}\) by \((u_{\star x}+u_{\star y}-u_{xy})/2\). This handles the cut-lattice parity condition rather than inadvertently counting in \(\mathbb Z^E\).

**2. Quaternion quotients: distinguish two separate saturation issues.** Sturmfels, *Gröbner Bases and Convex Polytopes*, is a source for the codimension-two Gale description; Bruns–Ichim’s *Normaliz: algorithms for affine monoids and rational cones* is directly relevant to the fixed-cone Hilbert series.

There is an exact check on the input lattice. Write \(r_1=(\alpha,s\alpha)\), \(r_2=(\beta,t\beta)\). Integrality of \(u r_1+v r_2\) on the first layer forces \(u+v,u-v\in\mathbb Z\). Thus the only possible extra coset is represented by \((r_1+r_2)/2\); the second layer admits it exactly when \(s\equiv t\pmod2\). So **only \((1,3)\) and \((2,4)\) require index-two saturation**. Separately, even after that saturation, the orbit sums generate the fixed **real cone** but need not generate its lattice points as a monoid. The Hilbert series needed for \(F_g\) is that of the cone intersected with the full integer kernel of \(g-I\) in the quotient lattice.

**3. Transportation examples: both reduce to bounded flows on three nodes.** Schrijver’s *Theory of Linear and Integer Programming* supplies the network-matrix framework; Sturmfels’s *On vector partition functions* is relevant to the resulting coefficient extractions. The useful simplification here is that both capacity vectors have the form \((A_0,A_1,s)\) with \(A_0+A_1=s\). At height \(m\), every column is therefore specified by two **independent** integers
\[
0\le p_{x,y}\le A_0m,\qquad 0\le q_{x,y}\le A_1m;
\]
its entries in rows \(x,x+1,x+2\) are \(p,q,sm-p-q\). Starting from the array \(p=q=0\), interpret \(p\) as flow from \(x+2\) to \(x\), and \(q\) as flow from \(x+2\) to \(x+1\). The prescribed row sums are exactly flow conservation. Thus only two independent balance equations remain, and fixedness simply makes each flow variable constant on its column cycle.

This gives an exact check for every element with \(a\ne0\): each of its three column cycles visits all three \(x\)-values, so each cycle balances by itself. Hence
\[
F_g(m)=\bigl((A_0m+1)(A_1m+1)\bigr)^3.
\]
For \(a=0\), the same description gives a two-variable constant-term count, weighting each flow by its column-cycle length. It avoids interpolating any rotating-row fixed count and leaves only the row-fixing elements for the balance calculation.
