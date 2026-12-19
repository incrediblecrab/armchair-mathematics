I don’t know a published counterexample, and none of the three constructions is a counterexample without a divisor passing all the flag inequalities with \(V>0\) and \(Q<0\). The strongest simplification I see is for **the rank-five search: at fixed hyperplane weights, the least possible line weights already maximize \(V\) whenever a nef completion exists.** This follows from the stated definitions, not from a vanishing theorem.

**Exact nefness test for all three searches.** Write \(D=a\alpha-\sum_F z(F)x_F\), where \(\alpha=\sum_{F\ni i}x_F\), and set \(z(\varnothing)=0,\ z(E)=a\). For each interval of flats \(A\subsetneq B\), look for rational weights \(w_i\) on \(B\setminus A\) satisfying
\[
w(B\setminus A)=z(B)-z(A),\qquad
w(G\setminus A)\ge z(G)-z(A)\quad(A\subsetneq G\subsetneq B),
\]
where \(w(S)=\sum_{i\in S}w_i\). Do **not** impose \(w_i\ge0\) unless the displayed inequalities imply it. This is equivalent to Definition 1.1: by the Chow linear relations, every representative has coefficients \(w(F)-z(F)\) for some weights of total \(a\); on a flag the weights split into independent blocks between consecutive flats. Infeasibility therefore needs only one interval and a rational Farkas certificate. This also keeps symmetry reduction honest: heights may be orbit-constant without requiring a witness to be invariant under automorphisms that move its interval.

**Rank five: eliminate the completion search.** The sets \(H\setminus R\), for hyperplanes \(H\supset R\), partition \(E\setminus R\). Thus the interval \([R,E]\) is feasible exactly when \(a-c_R\ge B_R-k_Rc_R\). Set
\[
m_R=\max\!\left(0,\left\lceil\frac{B_R-a}{k_R-1}\right\rceil\right).
\]
If any \(m_R>2\), reject the profile. Otherwise, if any nef completion exists, \(c_R=m_R\) is one: lowering a height weakens every interval constraint where \(R\) is interior; intervals ending at \(R\) remain feasible because all lower heights are zero; and the only nontrivial interval starting at \(R\) is \([R,E]\). From the proposed quartic,
\[
\frac{\partial V}{\partial c_R}=12c_R^2\bigl(B_R-a-(k_R-1)c_R\bigr)\le0
\qquad(c_R\ge m_R).
\]
So one exact interval test and one volume evaluation per negative-\(Q\) profile suffice. For an explicit realization, append \((1,t,t^2)\), \(t^3+t+1=0\) in \(\mathbb F_8\), to the seven binary Fano columns, then dualize. The appended point lies on no Fano line because \(1,t,t^2\) are linearly independent over \(\mathbb F_2\). The classical De Concini–Procesi blowup construction and projective-bundle cohomology give the geometric check: exceptional twists \(1,2\) have zero derived pushforward on the \(\mathbb P^2\) fibers.

**Six-point plane: use the strict-transform normal bundle.** Contracting \(e_4\) and simplifying really does leave all seven nonzero vectors of \(\mathbb F_2^3\), so the Fano minor obstructs a characteristic-zero realization. For a characteristic-two Euler check, the useful classical tools are the blowup formulas in Fulton’s *Intersection Theory* and the exceptional-divisor exact sequence. After blowing up the \(k_L\) marked points on a line, its normal bundle in the threefold is \(\mathcal O(1-k_L)^{\oplus2}\). Writing \(B_L=\sum_{H\supset L}b_H\), the line’s contribution to the **unsigned** inverse Euler characteristic is consequently
\[
\sum_{j=1}^{c_L}(1-j)\bigl(1-a+B_L+j(1-k_L)\bigr).
\]
In particular \(c_K=1\) contributes zero **directly to Euler characteristic**, even though it can change the volume and the polarization calculation. That distinction gives a sign and indexing check on the reduced score.

**Vámos masks: use sparse paving for construction and LLPP for certification.** The classical stable-set construction in the Johnson graph \(J(8,4)\) applies: distinct proposed blocks intersect in at most two elements, so every mask specifies a matroid by declaring those blocks to be its circuit-hyperplanes and all other four-sets to be bases. For an independent check that does not assume realizability, use Larson–Li–Payne–Proudfoot, *K-rings of wonderful varieties and matroids*. In simplicial generators \(u_F=\alpha-\sum_{G\supseteq F}x_G\) (sum over proper flats, so \(u_E=\alpha\)), write \(D=\sum_F t_Fu_F\). Their exceptional isomorphism and Euler functional give
\[
Q=(-1)^d\deg_M\!\left[\frac{\prod_F(1-u_F)^{t_F}}{1-\alpha}\right]_d .
\]
All powers truncate integrally in the Chow ring. Computing this on the **final mask’s flat lattice**, rather than updating the old score, checks exactly the quantity in the conjecture independently of the tightening deltas.
