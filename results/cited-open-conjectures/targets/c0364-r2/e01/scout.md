I don’t know a pre-paper counterexample. Two subfamilies of the proposed searches can be ruled out exactly, and there is a sharper test for the rank-five search.

1. **Rank-five hives: test relative interior, not just dimension.** Use the Knutson–Tao hive model and Rassart’s polynomiality result (2004). Let \(P\) be the rational hive polytope, \(L(M)=\#(MP\cap\mathbb Z^6)\), and suppose \(L(1)=3\). If \(\dim P=2\), Ehrhart–Macdonald reciprocity gives the exact identity
   \[
   L(2)=6+\#(\operatorname{relint}P\cap\mathbb Z^6).
   \]
   Indeed, writing \(L(M)=aM^2+bM+1\) gives \(a+b=2\), while \(L(-1)=a-b+1\) counts the relative-interior integer hives. Thus **one interior hive among the three would certify failure at \(M=2\)**; if none is interior, the entire polynomial is \(\binom{M+2}{2}\). For an exact test in the six coordinates, maximize each rhombus slack over \(P\). The slacks with maximum zero give the affine hull; an integer hive is relatively interior precisely when every remaining slack is positive. This avoids inferring dimension from either the flag dimensions or the three integer points.

2. **Two-step Kostka shapes: Pieri excludes a nonrectangular family.** Take \(\kappa=(p,q^{\,n-2},0)\) and content \(a\) of length \(n\). Set \(T=q-\sum_i\max(q-a_i,0)\). For \(T\ge0\),
   \[
   K(M\kappa,Ma)=\binom{MT+n-2}{n-2};
   \]
   for \(T<0\) the count is zero. This follows from classical Pieri: after removing the determinant twist, the desired character is that of \(\mathrm{Sym}^{M(p-q)}V\otimes\mathrm{Sym}^{Mq}V^*\) minus the character with both exponents lowered by one. At the specified weight, a pair of monomials has fixed exponent differences \(M(a_i-q)\); its coordinatewise minima form a weak composition of \(MT\). Subtracting the weak-composition count for \(MT-1\) gives the formula. Thus the four-letter \((p,q,q)\) cases with base count three **all give the triangular branch**, and the five-letter \((p,q,q,q)\) cases never have base count three. The smallest control is \(\kappa=(2,1,1)\), \(a=(1,1,1,1)\). For the remaining shapes, De Loera–McAllister’s *Vertices of Gelfand–Tsetlin Polytopes* (2004) gives a tiling-matrix method for computing the dimension of the face containing a pattern—not just detecting a fractional vertex.

3. **Three factors: exclude every output with at most two rows.** Every contributing intermediate \(\theta\) then has at most two rows. The \(GL_2\) Clebsch–Gordan rule makes each factor multiplicity-free: writing \(\theta=(\alpha_1+\beta_1-i,\alpha_2+\beta_2+i)\), the two LR conditions cut out an integer interval in \(i\) whose endpoints scale by \(M\). Three unit summands therefore give exactly \(2M+1\). An in-range control is \(\alpha=\beta=\gamma=(3,1)\), \(\tau=(7,5)\): the intermediates are exactly \((6M-i,2M+i)\) for \(0\le i\le2M\), each contributing one. For genuine three-row outputs, Steinberg’s tensor-product formula gives an independent exact check on each entry of the proposed intermediate table: the \(A_2\) Kostant partition function at \(s\alpha_1+t\alpha_2\) is \(1+\min(s,t)\) for nonnegative integers \(s,t\), and zero otherwise.

These exclusions support the predicted branches in the stated subfamilies; they do not decide the general conjecture.
