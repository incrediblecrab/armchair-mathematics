[
  {
    "idea": "Run the class-table tests first: Th on involutions, then Co1 with stabilizers Co3, Co2 and 2^11:M24.",
    "why": "These are the cheapest exact decisions. The Th subtotal still leaves room for a violation; all three Co1 actions can reuse one centralizer table.",
    "compute": "For Th, sum 1/c over every class with odd centralizer order c, retaining repeated orders. For each Co1 stabilizer H, take its stored class fusion into Co1 and sum 1/c_i over the Co1 class indices absent from the image. Test Co3 first: independently, a class misses Co3 exactly when the Leech quadratic form vanishes on ker(g−I) modulo 2.",
    "progress_signal": "Return the action, the complete list of contributing class labels and centralizer orders, and their reduced sum A/B. Only 325A<89B certifies a counterexample; equality does not."
  },
  {
    "idea": "Test Ω_{2m+1}(3) on both square- and nonsquare-norm lines in one class pass, starting with m=3.",
    "why": "The first two actions have degrees 378 and 351. Every element has eigenvalue 1, but its fixed vectors need not represent the desired norm. The same calculation decides both signs, including for nonsemisimple elements.",
    "compute": "Use Q=z²+Σx_i y_i. For each class representative g of O(Q) with determinant and spinor norm both trivial, restrict Q to ker(g−I) and ker(g+I). For target s=1 or −1, add 4/|C_O(g)| if neither restriction represents s. Over F3 a restriction misses s exactly when its nondegenerate quotient is zero or is a line of the opposite norm. The factor four conditions on Ω, so no class-splitting calculation is needed.",
    "progress_signal": "Produce both exact fractions at m=3, then at m=4. In the degree-3321 square-norm action, 5/41 from order 41 is a subtotal to check, not the result."
  },
  {
    "idea": "Extend Sp_{2m}(q) on minus-type quadratic refinements to (m,q)=(3,4) and (7,2) first.",
    "why": "The logged binary values near 0.32 make this a relatively close family with an inexpensive exact rank calculation. Changing the field tests a different possibility from merely increasing the binary rank.",
    "compute": "Fix a plus form Q and put H=O(Q). For h in H and F=ker(h−I), average q^(−dim F) times the indicator that Q vanishes on F. This is exactly δ_minus. Evaluate by summing over embeddable quadratic-space types U of dimension d: the term is Σ_j N_j(U) q^(−j)(−1)^(d−j) q^binom(d−j,2)/|Aut(U)|, where N_j counts totally singular j-spaces of U.",
    "progress_signal": "Return exact fractions for the two seeds. Continue with even prime powers q and m≥3, omitting m≤6 at q=2; convergence of the logged values is not a higher-rank certificate."
  },
  {
    "idea": "Screen PSU_n(q) on totally singular Hermitian lines, combining the general recurrence with the q=2 determinant-sensitive cases.",
    "why": "The nondegenerate-line exclusion does not apply. This test costs O(n²) rational operations per divisor of q+1, and imposing determinant one matters at small parameters.",
    "compute": "Set h=q+1. For each r dividing h, set a_r(0)=1 and k a_r(k)=Σ_{j=1}^k b_r(j)a_r(k−j). With brackets denoting indicators, b_r(j)=[r=1]+(−1)^(j+1)[r|j]/h^(j−1)−c_r(j), where c_r(j)=h[r|j]/(q^j+1) for odd j and (q²−1)[2r|j]/(q^j−1) for even j. Then δ=Σ_{r|h} φ(r)a_r(n), with no division by h. This counts lifts having no non-norm-one field eigenvalue and no repeated norm-one eigenvalue.",
    "progress_signal": "Recover 39/112 at (n,q)=(3,3) and 4453/10395 at (6,2), then screen untested small fields and dimensions. Exclude the nonsimple (3,2) seed."
  },
  {
    "idea": "Screen PSp_{2n}(q) on totally isotropic 2-planes for q=2,3,4,5,7.",
    "why": "The field cutoff leaves five series, and each coefficient is cheap. These are plane stabilizers, not the orthogonal stabilizers of quadratic refinements. Start at (n,q)=(3,2) and (2,4), skipping nonsimple (2,2).",
    "compute": "Put f=gcd(2,q−1), t=(q−1−f)/2, b=(q+1−f)/2, c=(q²−q−2b)/4 and L=fq/(q²−1)+t/(q−1). Set h_j=fq^j/(q^(2j)−1)+(t+2c[2|j])/(q^j−1)+b/(q^j−(−1)^j). Extract δ=[u^n](1+Lu)(1+u/(q+1))^b exp(−Σ_{j=1}^n h_j u^j/j)/(1−u). The restrictions allow combined linear-primary dimension at most two, no non-self-reciprocal quadratic, and multiplicity at most one for each self-reciprocal quadratic.",
    "progress_signal": "Recover 31/80 at (2,3), then compare each new coefficient exactly. The stated large-field bound already exceeds 89/325 for q≥8."
  },
  {
    "idea": "Test split E6(q)/P1 at q=2, then reuse the Weyl-group data for other prime powers q<181.",
    "why": "This merges all endpoint-parabolic proposals. The first action has degree 139503. Its Weyl derangement fraction 371/810 is not its finite-field answer; resolving the singular semisimple contribution makes this the most expensive surviving calculation.",
    "compute": "Work in the simply connected cover with weight lattice X, W=W(E6) and J=W(D5). For each Weyl class representative w and each w-stable closed root subsystem R, compute A(R)=[X:(qw^(−1)−I)X+ℤR] by Smith normal form. Subtract counts for strict supersystems to obtain M(R) for exact vanishing system R. Retain R when W(R)w misses every conjugate of J. Sum M(R)/(|C_W(w)|A(∅)) over retained pairs. Connected-centralizer torus averaging includes the commuting unipotent parts.",
    "progress_signal": "For each w, first check Σ_R M(R)=A(∅). Return the exact fraction at q=2 before sweeping fields. The bound (371/810)(1−72/(q−1)) excludes q≥181."
  },
  {
    "idea": "Close the three-equal-block A_{3k} proposal with a long-cycle sieve before running partition dynamic programming.",
    "why": "The proposal reduces the search to 2≤k≤19. In fact a short exact lower-bound calculation excludes those parameters too.",
    "compute": "Put n=3k. Take all n/2<j<n with 3 not dividing j and with either j odd or j>2k. Such a cycle fits no fixed block, cannot alternate between two moved blocks, and cannot cycle through three blocks. These events are disjoint. Sum 1/j for j≤n−2; for j=n−1 add 2/j if j is odd and zero otherwise. At k=5 also add 6/49 for having a 7-cycle: its expected count is 1/7, the double-cycle probability is 1/49, and it cannot coexist with the counted longer cycles.",
    "progress_signal": "The minimum of these 18 rational lower bounds is 1/11+1/13+6/49 at k=5, already above 89/325. Together with the proposed k≥20 bound, this leaves no parameter."
  },
  {
    "idea": "Close Ω^-_{2m}(2) on nonsingular vectors by counting all fixed nonzero vectors.",
    "why": "The order-17 subtotal at m=4 understates what fixed-space parity alone forces. No signed-partition or composite-order enumeration is needed.",
    "compute": "There are two orbits on nonzero vectors, singular and nonsingular, so the expected number of fixed nonzero vectors is exactly 2. Both O-orbits remain transitive under Ω because each vector stabilizer contains a rank-one symmetry. For g in Ω, dim ker(g−I) is even; if nonzero, the kernel therefore contains at least three nonzero vectors.",
    "progress_signal": "At least 1−2/3=1/3 of the elements fix no nonzero vector at all. They derange the nonsingular-vector action, excluding every proposed m."
  },
  {
    "idea": "Close the F4-structure block actions of GL_{2m}(2) using the multiplicity-one eigenvalue event.",
    "why": "A single simple eigenvalue 1 rules out both ways to fix a field: its odd multiplicity prevents commuting with a generator, and its size-one block prevents interchanging the generators.",
    "compute": "The primary decomposition splits off a unique 1-line and an invariant complement without eigenvalue 1. Since GL_1(2) is trivial, this event has exactly the no-1-eigenvalue proportion in GL_{2m−1}(2), namely Σ_{j=0}^{2m−1}(−1)^j/∏_{i=1}^j(2^i−1), by subspace Möbius inversion.",
    "progress_signal": "The odd partial sums increase from the degree-three value 2/7. Thus δ≥2/7>89/325 for every proposed m, even after including semilinear stabilizers."
  },
  {
    "idea": "Close the PSL_d(3) 2-space series for d=8m+4 by bounding its coefficient tail.",
    "why": "The supplied d=4 value is 33/65. From d=12 onward the determinant correction and truncation error are uniformly too small to produce a violation.",
    "compute": "Write E_s(u)=∏_{i≥1}(1−u/s^i), F(u)=(1+u)E_3(u)^2 E_9(u²)^3 and H(u)=E_81(u⁴)^2. The proposed coefficient is [u^d](F(u)/(1−u)+H(u)). The product inequality ∏(1−x_i)≥1−Σx_i gives F(1)≥343/1024. At radius 2 the absolute coefficient sums of F and H are at most 3 exp(7/2)<243 and exp(2/5)<3, respectively.",
    "progress_signal": "For d≥12 this gives δ≥343/1024−243/8192−3/4096=2495/8192>89/325. No parameter sweep remains."
  }
]
