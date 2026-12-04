[
  {
    "idea": "Characterize P by finite, simultaneous circuit obstructions over the integers.",
    "why": "For a fixed exponent, different characteristics may fail at different indices. A joint certificate can exclude them all without requiring one universally hard index. This is the most direct proposed criterion for P, conditional on auditing the universal family U.",
    "compute": "Recover the turn-19 dependency chain, repair the l09 coefficient notation, and check the whole build and axioms of P_iff_U_hard. For each index, encode layout choices by orthogonal idempotents summing to one, with separate gate parameters and equations for every formal coefficient, including those above the target degree. A proper joint ideal gives one residue field realizing all budgets; a unit-ideal certificate uses only finitely many indices.",
    "progress_signal": "Prove the two-index test: x+2 and x+3 each admit a one-gate circuit over some field, but together force 2=3=0. Then prove that P is equivalent to a finite unit-ideal certificate for every exponent. The equivalence alone does not supply those certificates."
  },
  {
    "idea": "Compute only the diagonal of the verifier's Boolean multilinearization.",
    "why": "The diagonal H(T) has degree at most the witness count r. Unlike exponential-index packing, extracting the answer from a small circuit for H costs only polynomially many gates. The difficult operation is forming H when multiplication inputs share witnesses.",
    "compute": "On each witness monomial with support size j, prove that diagonal multilinearization gives T^j and Boolean summation gives 2^(r-j). Thus the sum is Σ_j 2^(r-j)[T^j]H: in characteristic two it is [T^r]H, and when 2 is invertible it is 2^r H(1/2). At a product, condition on shared bits before multiplying the two disjoint-witness normal forms.",
    "progress_signal": "A Lean extraction lemma with a polynomial gate bound from Computes H s. The next meaningful bound is on the total number of distinct conditioned gates for U, not the overlap at any single gate."
  },
  {
    "idea": "Pack Boolean summation into one ordinary coefficient over the original field.",
    "why": "One construction covers every characteristic and removes both extension-field descent and modular reduction. It isolates the unresolved cost: repeated coefficient extraction, not building the packed circuit.",
    "compute": "Take B=2^b at least two and larger than every witness exponent, Y_i=T^(B^i), N=B^r−1, and S(Z)=∏_{j<b}(1+Z^(2^j))+Z^(B−1). Set H=g(x,Y)∏_i S(Y_i). For a witness monomial, the unique complementary digits have weight two exactly at absent witnesses. Prove deg_T H≤2N and an O(1+rb) added-gate bound.",
    "progress_signal": "With B=4 and g=x y₀² y₁+y₀, prove [T^15]H=x+2 over the integers, then the general identity. Exactly rb odd-coefficient sections isolate the answer; a polynomial circuit-size bound for those sections on U would be new."
  },
  {
    "idea": "Compress a gate relative to its actual uses, and test the method against the equality kernel.",
    "why": "The log excludes small summaries for arbitrary truth tables, not layout-dependent summaries. The equality kernel distinguishes these approaches on a linear-size verifier and gives a check against overclaiming a lower bound.",
    "compute": "Propagate reachable spaces R forward and context spaces C backward under the pairing ⟨u,c⟩=Σ_e u(e)c(e). Prove multiplication descends to the quotients by R∩C⊥: an invisible u satisfies ⟨ub,c⟩=0 for every reachable sibling b. Test K(u,y)K(v,y), where K is the product of bit-equality indicators. On Boolean u,v its sum is the identity matrix, while regrouping factors by bit gives local pairing ranks at most two.",
    "progress_signal": "Derive an O(s(w+1)^3) simulation for layouts of maximum pairing rank w. On the same example, prove fixed extension-field probes with linear readout need total extension degree at least 2^r. That rules out the probe method, not small output circuits."
  },
  {
    "idea": "Build characteristic-independent identity minors for the Hamiltonian-cycle polynomial.",
    "why": "This has a cheap exact test and an exponential lower-bound target for a precisely specified model: branching programs reading each tail group once. It does not assume unrestricted circuits respect a tail partition.",
    "compute": "Fix a balanced tail set A. For each head set S≠A of size |A|, choose a Hamiltonian cycle mapping A onto S. Construct it by merging permutation cycles via successor swaps between tails in the same group. Take the chosen cycle's A-edges as its row and its complementary edges as its column; mismatched choices repeat a head.",
    "progress_signal": "Exhibit the 19-by-19 identity minor for six vertices and three tails, then prove rank at least binomial(m,|A|)−1 over every field and derive the stated branching-program width bound."
  },
  {
    "idea": "Use one multiplicity-preserving parse-tree encoding for weighted coefficient and Hamiltonian-path reductions.",
    "why": "Both reductions need the same invariant: one contribution per ordered computation, including repeated predecessors. The binomial-product target has a checkable gadget before attempting the more expensive path construction.",
    "compute": "Prove a positive layer (t,k) is a weighted sum of ordered trees with at most (t+1)k layer nodes: gate indices decrease and the live indices at each depth sum to at most k. Separately prove the weighted 3-CNF base-8 gadget: target variable digits 1 and clause digits 4, with slack items 1 and 2. A satisfied clause has exactly one slack completion, and no digit carries.",
    "progress_signal": "Recover exactly two xz trees for (x+z)² over the integers and prove the clause gadget preserves weights modulo two. A full reduction still needs unique padding and auxiliary choices; a path projection additionally needs exactly one path per encoding."
  },
  {
    "idea": "Make fixed-budget characteristic transfer effective with a certified good-prime threshold.",
    "why": "This strengthens the logged eventual-agreement result: one prime above an explicit threshold would decide the characteristic-zero feasibility test for that index and budget. It does not provide a uniform exponent.",
    "compute": "For one layout, use a characteristic-independent effective Nullstellensatz degree bound to form the integer Macaulay matrix for ideal membership of 1. Bound minors of both the matrix and its augmentation so that reduction above the bound preserves both ranks. Then take the maximum threshold across the finitely many layouts.",
    "progress_signal": "Verify that the layout (x+c)² for x²+1 is feasible exactly in characteristic two via 2c=0 and c²=1. The substantive deliverable is a proved threshold B(m,s), even if too large for practical search."
  },
  {
    "idea": "Descend circuits with a low-dimensional span of gate constant terms, independently of extension degree.",
    "why": "This targets a case not covered by finite-extension simulation: the constants can generate an extension of arbitrarily large degree while the relevant scalar products occupy a small space.",
    "compute": "Start with gate constant terms in span_F{1,α} and degree-d output over F. Replace endpoint scalars a+bα in the positive-layer recurrence by a+bT. Bound retained T-degrees by (s+1)d, compute their coefficients by convolution, and apply an F-linear functional on the span of the needed powers of α fixing 1.",
    "progress_signal": "A Computes descent theorem with a polynomial budget in s,d and no dependence on the degree of α. It must state the gate-constant-term hypothesis explicitly; arbitrary circuits need not satisfy it."
  },
  {
    "idea": "Contract witness-linear triangular matrix products by determinants in characteristic two.",
    "why": "This offers an inexpensive restricted collapse theorem even with large free-variable degree. It applies when state paths have few strict transitions, a restriction not established for U.",
    "compute": "For r upper-triangular two-by-two factors linear and homogeneous in r witnesses, expand the upper-right entry by its unique transition position j. Full witness support forces a permutation. Its contribution is det M_j, with rows from the upper-left entries before j, upper-right at j, and lower-right after j.",
    "progress_signal": "Prove the Boolean sum equals Σ_j det M_j over 𝔽₂, then give a polynomial gate bound for polynomial-width triangular products with a fixed bound on strict transitions."
  },
  {
    "idea": "Use cyclic carries to extract the packed sum for ordered matrix products.",
    "why": "For this restricted input format, a transfer matrix can select positive multiples of 2^r−1 without listing a dense remainder. General verifier circuits do not come with the required ordering.",
    "compute": "For r>0 and digits 0≤c_j≤d, prove Σ_j 2^j c_j is a positive multiple of 2^r−1 iff there is a unique cyclic tuple 1≤a_j≤d with a_j+c_j=2a_(j+1). The weighted sum fixes a₀; summing the transitions gives Σ_j(a_j−1)=Σ_j c_j−r. Pair each coefficient matrix of an ordered factor A_j(Z_j) with its carry transition.",
    "progress_signal": "Prove that tracing over the carry index selects exactly the desired packed coefficients for uᵀ∏_j A_j(Z_j)v, with cost polynomial in r, d, and width rather than 2^r."
  }
]
