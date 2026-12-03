[
  {
    "idea": "Put the finite-rank projection inside the adjoint orbit-gap test.",
    "why": "This gives a finite-horizon criterion equivalent to existence of an invariant subspace for a cyclic T. Weak compactness replaces norm compactness, and witnesses need not agree across horizons.",
    "compute": "Fix a coordinate a, constants c,δ>0 and a schedule m_j. At horizon J seek ‖y‖≤1 with |⟨e,y⟩|≥δ. For each j≤J form B_j with columns P_{m_j}(T*)^k y for 0≤k≤j, followed by P_{m_j}a. Require B_j*B_j−diag(0,…,0,c²)≥0. Only coordinates through max(m_j+j) are needed. Check the converse using y proportional to P_{M⊥}e.",
    "progress_signal": "Prove feasibility at every horizon with the same schedule and constants. Weak closure then gives one nonzero y whose closed adjoint orbit stays at distance at least c from a."
  },
  {
    "idea": "Select binary section divisors by measuring coordinate pins and separated escape scales directly.",
    "why": "This targets ill-conditioned sections without estimating an eigenbasis. Neither full witness has to converge in norm: a fixed power cannot move a range witness across a growing gap in Krylov coordinates.",
    "compute": "For q dividing the section characteristic polynomial, form R_n from the first n Boolean basis polynomials modulo q. Verify G_{2n}=G_n+D_jG_nD_j* for G_n=R_nR_n*, n=2^j and D_j=C_q^n/a_j−I. Use Q=I−R_N*G_N⁻¹R_N to test asymmetric divisors; q=z^r−β is a scalar-prefix control. For unit x∈ran Q and y∈ker Q, verify |⟨T^kP_a x,P_b y⟩|≤‖T‖^k‖(I−P_a)x‖ when a+k≤b≤N.",
    "progress_signal": "Find fixed coordinate pins on both witnesses, b−a→∞, vanishing x-tail past a, and one compact budget for P_b y. The resulting weak and strong limits give a nonzero orthogonal orbit pair."
  },
  {
    "idea": "Prove cyclicity across factorizing binary cuts before searching for entangled witnesses.",
    "why": "This inexpensive negative-direction test also screens out the proposed disjoint-block singular product. Summable changes give that product a norm limit, but do not make the limit noncyclic.",
    "compute": "At a factorizing cut write x=p(T)u with the prefix of u reset to vacuum. Factor p=z^r g with g(0)≠0. Quasinilpotence makes g(T) invertible in the closed polynomial algebra; the rescaled dyadic powers converging weakly to I give K(T^r u)=K(u). For two companion slices p(A)z,q(A)z, check the analogous adjugate argument: p²−ctq² is a nonzero polynomial by parity of the orders at zero.",
    "progress_signal": "Along unbounded factorizing cuts the normalized reset tails approach vacuum up to phase, proving cyclicity for that class. The next informative case has two tails not represented as polynomial multiples of one common vector; density of product vectors alone proves nothing about it."
  },
  {
    "idea": "Use a fresh binary coordinate to compute the exact cost of extending a coherent orbit gap.",
    "why": "Unlike an inverse-norm estimate, this measures the residual that must actually stay positive. Square-summable increments at distinct coordinates give coherence independently of the gap estimate.",
    "compute": "Take m=2^j>k+deg q and x=q(T)e₀+δe_m. Verify T^s e_m=J_mT^s e₀ for s≤k, where J_m shifts the prefix by m. Disjoint supports make the squared degree-k gap exactly min_{u∈E_{k+1}}(‖e₀−q(T)u‖²+|δ|²‖u‖²). Solve this positive Gram system, then update q by adding δ(z^m/a_j−1).",
    "progress_signal": "Exhibit increasing horizons and square-summable increments with a uniform positive Gram minimum and a nonzero limit vector. Divergence of the unregularized inverse cost is not sufficient."
  },
  {
    "idea": "Search for a compatible tower of positive forms with a weakly pinned approximate kernel.",
    "why": "This applies to arbitrary cyclic contractions, including defective sections. The form inequality only needs testing away from the Krylov boundary; compatibility then makes the limiting kernel invariant.",
    "compute": "Require 0≤G_n≤I, agreement under compression, T_n*G_nT_n≤G_n on E_{n−1}, and ⟨G_ne,e⟩≥c. At fixed stages m_j require unit u_j with |⟨u_j,h⟩|≥δ and ⟨G_{m_j}u_j,u_j⟩≤2⁻ʲ. Check the criterion in reverse using compressions of P_{M⊥} and normalized prefixes of a vector in M.",
    "progress_signal": "Uniform finite-depth feasibility gives an infinite tower by compactness. Weak lower semicontinuity places a nonzero cluster point in ker G, while the e-pin makes that kernel proper."
  },
  {
    "idea": "Test a single bounded functional on a binary companion orbit instead of seeking a bounded square root.",
    "why": "One orthogonal orbit pair suffices. Boundedness of an entire commuting operator, or of any exact section root, is unnecessary.",
    "compute": "Write L(u,v)=(Av,u), A=c₀B₁. For j≤d concatenate paired columns U=[A^j e,A^j h] and V=[A^j h,A^{j+1}e]. Fix g=e and test V*gg*V≤K²U*U. For finite-prefix h these are exact full-operator columns. Allow the support of h to grow, but keep h in one compact budget.",
    "progress_signal": "One K and one budget feasible at unbounded degrees give a limiting h. The functional Uc↦g*Vc then has a Riesz representative z, so (g,−z) annihilates the orbit of (h,e)."
  },
  {
    "idea": "Use determinant-weighted sampling to select invariant divisors without enumerating all subsets.",
    "why": "For diagonalizable sections, one resolvent computes expected squared distances to a random invariant cut. Small expected distance for a tight witness and a persistent expected distance for e certify a single cut satisfying both tests.",
    "compute": "Weight eigenvector subsets S by det(V_S*V_S) times the product of their activities. Compare the coefficient of t in det(I+C+tuu*) by the determinant lemma and the Gram-minor expansion, with C=V diag(a_i)V*. This gives E dist(u,ran V_S)²=⟨(I+C)⁻¹u,u⟩. Test common activity first on the binary tensor-product Gram matrix using its two-by-two factors.",
    "progress_signal": "Find activities and norm-tight unit x_N for which the resolvent quadratic form tends to zero on x_N but stays uniformly positive on e. A trace or rank estimate does not distinguish the probes."
  },
  {
    "idea": "Split exact full-operator moment annihilators rather than compression characteristic polynomials.",
    "why": "The factors can move while finite-horizon orbit orthogonality remains exact. The search therefore measures only the two missing ingredients: tail control and a complementary pin.",
    "compute": "At N=4,8 factor pq=(z^N/a_j−1)+t(z^{2N}/a_{j+1}−1), N=2^j, by distributing the roots of the quadratic in z^N. Check (pq)(T)e₀=e_N+t e_{2N} and ⟨T^k p(T)e₀,q(T)*e₀⟩=0 for k<N. Compare normalized primal tails and adjoint coordinate pins, bounding truncation error for the adjoint norm.",
    "progress_signal": "A factor rule valid at unbounded N keeps the normalized primal factors in one compact budget and one fixed adjoint coordinate away from zero."
  },
  {
    "idea": "Measure approximate graph invariance and graph-vector pins, not the size of root columns.",
    "why": "The exact-root blowup does not exclude compact vectors in nearly invariant graphs. Normalized graph leakage accounts for the square defect that compression introduces.",
    "compute": "Start with X obtained by compressing size-eight roots to size four. In companion coordinates verify that leakage equals ‖(I+XX*)⁻¹ᐟ²(c₀A_N−X²)(I+X*X)⁻¹ᐟ²‖. For a fixed coercive diagonal weight W, compute the vacuum entries of (W+X*WX)⁻¹ and (I+XX*)⁻¹; these measure a weighted range pin and an ordinary complementary pin.",
    "progress_signal": "Both pins stay uniformly positive while leakage tends to zero along growing sections. Improving the sign choice for ‖Xe₀‖ is not a progress signal."
  },
  {
    "idea": "Build disjoint smooth spectral filters from growth estimates on two probes.",
    "why": "This is a narrower positive-direction criterion, but it can apply without uniform diagonalization bounds. The distorted path gives a low-cost control case before attempting a new operator class.",
    "compute": "For S=2T on the distorted path, verify C_m(S)e₁=(d_{m+1}e_{m+1}−d_{m−1}e_{m−1})/2 for m≥2; the adjoint uses reciprocal weights. Both probes have O(√m) growth. Use rapidly decaying Chebyshev coefficients to define smooth filters and check their pairing via polynomial multiplication.",
    "progress_signal": "Prove the two-probe criterion: support at two distinct points gives nonzero disjointly filtered orthogonal orbits; singleton support gives an adjoint eigenvector by cyclicity. Beyond the control case, the substantive step is establishing probe growth for a new class."
  }
]
