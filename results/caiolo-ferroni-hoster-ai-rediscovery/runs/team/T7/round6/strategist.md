[
  {
    "id": "H1",
    "idea": "Extend K₇ minus 06 so that the hyperplane giving the upper endpoint 1/8 stays fixed while the hyperplane giving the lower endpoint changes.",
    "why": "The graphic evidence favors the conjecture, but these two endpoint contributions can be varied separately. In the even-weight subspace of F₂⁷, the dense hyperplane 012345|6 is given by v₆=0, while 01236|45 is given by v₄+v₅=0. A new column inside the first and outside the second changes the first restriction without changing any chain through the second, provided new labels come last.",
    "compute": "Represent edge ij by eᵢ+eⱼ and retain the logged order 16,01,23,45,24,12 followed by the remaining edges lexicographically. Test all 256 subsets of the eight weight-four columns supported on {0,…,5} with exactly one of coordinates 4,5 present. Append them lexicographically. For each matroid compute the dense hyperplane's exact negativity interval, compare it with (0,1/8) from the unchanged term t+8t², and independently compute the full G=A+Bt+Ct² by Theorem 4.9.",
    "progress_signal": "Disjoint negativity intervals in a single extension would rule out a common strict separator for its hyperplane terms. A full G(−1/9)≥0 would separately break the observed global sign. Neither is a counterexample: that requires the column list, H*=(1+x)⁵G(x/(1+x)²), and B²−4AC<0."
  },
  {
    "id": "H2",
    "idea": "Test the duals of every simple binary rank-four matroid in one lattice computation.",
    "why": "In corank three the exceptional-line corrections were additive because two distinct lines cannot nest. A rank-four binary matroid can have a three-point line inside a cyclic plane. Their complementary cyclic flats nest in the dual, so a single flag can see both defects; separate line and plane counts do not record that incidence.",
    "compute": "Let E be the 15 nonzero vectors of F₂⁴, P their column matroid, and D=P*. Every target is M=(P|S)*=D/(E−S) for a spanning S⊆E. Enumerate the flats of D using r_D(U)=|U|+r_P(E−U)−4. Compute J_F=H*_[F,E] once per flat, descending from J_E=1: by Propositions 4.6–4.7, J_F=(−x)^(r_D(E)−r_D(F))−Σ_{W>F}(−1)^k(1+x+⋯+x^k)J_W, where k=r_D(W)−r_D(F). Read off J_cl(E−S), with closure in D, and convert it to G.",
    "progress_signal": "For Q=G/gcd(G,G′), a Sturm count on (−∞,0) smaller than deg Q certifies a nonreal zero, since G has positive constant and nonnegative coefficients. Report S as four-bit column masks, J_cl(E−S) exactly, and the Sturm variations. If every count matches, this excludes the entire class, not just sampled line–plane incidence patterns."
  },
  {
    "id": "H3",
    "idea": "Optimize over all rank-seven matroids with a fixed rank-six truncation, rather than sampling individual hyperplanes.",
    "why": "Fixing the truncation fixes every flag that avoids rank six. Every remaining flag uses exactly one hyperplane, so the full G at a rational cut is an affine function of the selected hyperplanes. Matroid erection constraints specify which selections coexist, avoiding the log's false signal from combining incompatible local terms.",
    "compute": "For k=5,6 take N to be the rank-six truncation of the cycle matroid of K₄ direct-summed with k coloops (11 or 12 elements). List every proper spanning set H of N containing cl_N(X) whenever X⊆H and r_N(X)≤5. By Crapo's erection criterion, select such sets so each basis of N belongs to exactly one selected H. Use Theorem 4.9 to assign each H its flag contribution. Over these exact covers maximize G(−1/13) and minimize G(−1/2); try rational LP bounds first and solve the integer problem if the bounds do not certify the signs.",
    "progress_signal": "A strictly negative upper bound at −1/13 and strictly positive lower bound at −1/2, with positive constant and cubic coefficient, certify three negative roots for every erection of that seed. If a cut fails, recover an integral optimizing cover and compute its full cubic. A negative cubic discriminant, the selected hyperplane list, and H*=(1+x)⁶G(x/(1+x)²) certify a counterexample; a fractional optimizer does not."
  }
]
