[
  {
    "idea": "Formalize one shared Lean reduction: P fails if and only if there is a finite odd Boolean gate g with singletonSum(g) > √deg(g).",
    "why": "This gives every balanced-seed search the same proof endpoint and identifies a sharp inequality that would suffice for answer_P. It does not assume the original function is balanced.",
    "compute": "Prove the disjoint-block composition identity for singleton coefficients of a balanced inner gate and the product upper bound on degree. For the converse reduction, use the odd lift G(x,t)=t·f(tx): its singleton sum is singletonSum(f)+E[f], and its degree is at most deg(f)+1. Replacing f(x) by −f(−x) preserves its singleton sum and reverses its mean.",
    "progress_signal": "One verified seed with L²>d and L>0 gives answer_notP by iteration. If no odd seed exists, the lift gives singletonSum(f) ≤ √(d+1) ≤ √2·√d for d≥1; degree zero has singleton sum zero."
  },
  {
    "idea": "Retire three searches by exact layer-moment bounds before spending solver time: the balanced cubic seed, the 11-bit quintic seed, and the 13-bit degree-seven seed.",
    "why": "For W the sign sum and q the odd part of the symmetrized gate, singletonSum=E[Wq(W)], |q|≤1, and q has no greater degree. Short identities checkable on odd monomials already obstruct these targets.",
    "compute": "At (n,d)=(11,5), verify E[Wq]=(33q(5)+q(11))/16. At (13,7), verify E[Wq]=13(66q(3)+165q(5)+32q(9)+3q(11))/1344. For cubics, reflect coordinates and restrict zero-singleton coordinates to the better slice until all remaining singleton coefficients are positive, hence at least 1/4 by granularity. For m≥10, E|W|/m=binom(2⌊m/2⌋,⌊m/2⌋)/4^⌊m/2⌋<1/4. For m=8,9 the respective moment identities (7q(4)+2q(6))/5 and 9q(5)/5 give at most 9/5<m/4. Pad the remainder to seven bits.",
    "progress_signal": "On seven bits E[Wq]=7(q(3)+q(5))/8. Reaching 7/4 forces q(3)=q(5)=1 and hence q(7)=0 by cubic interpolation. The endpoint signs agree; use −f(−x) if necessary to make both +1. Then (1−f)/2 vanishes on weights 0,1,2 and 7. Its only possible monomials are triples with nonnegative coefficients, so vanishing at weight 7 forces it to be zero, a contradiction. The other two bounds are 34/16<√5 and 3458/1344<√7. These exclude the proposed targets, not P."
  },
  {
    "idea": "Run the unrestricted 12-bit odd quintic search using its two forced Hamming-layer profiles.",
    "why": "This is the strongest remaining uniform-bias search with an exhaustive negative outcome. Both profiles have singleton sum 9/4, and each has a layer with exactly one negative output, giving free coordinate-symmetry breaking.",
    "compute": "Enumerate the negative counts on weights 0,1,2; recover the odd quintic layer polynomial and check the remaining counts. Verify that L>√5 leaves exactly (0,3,9,1,9,162) and (0,4,13,4,1,148) through weight 5. Fix the unique negative triple or quadruple to a canonical subset. On 2048 antipodal signs impose those counts and zero integer Walsh sums on levels 7,9,11. The selector-slice six-face formulation is an alternative encoding of the same search.",
    "progress_signal": "A table passing a full integer Walsh transform gives L²=81/16>5. Two checked infeasibility certificates exclude all odd 12-bit quintic seeds, not merely a symmetry class."
  },
  {
    "idea": "Screen off-center fixed points by univariate arithmetic before solving for any truth table.",
    "why": "A degree-d gate with acceptance polynomial Q and an interior fixed point r satisfying Q′(r)²>d can amplify even when its fair-input slope cannot. The fixed point need not be dyadic.",
    "compute": "For cubics on 12 bits, enumerate the 384982 choices for counts on weights 0 through 3. Recover Q(p)=Σ c_s p^s from b_j=Σ_{s≤j} binom(12−s,j−s)c_s; discard impossible later counts and isolate roots of Q(p)−p exactly. Lift only surviving profiles to degree-three Boolean tables. A targeted quartic follow-on is Q=7p−17p²+10p³+p⁴ on 13 bits: fix the seven accepting singletons and the count of 285 accepting triples.",
    "progress_signal": "A table and isolating interval certify a gain strictly above √d. A lexicographic threshold on O(k) fair bits approximates r closely enough for k iterations while retaining derivative bounded away from zero. Exhausting the cubic profiles excludes the common-bias, single-gate cubic fixed-point route, not gains obtained by separately orienting inputs."
  },
  {
    "idea": "Search the remaining small orbit tables directly, without requiring a cubic threshold representation.",
    "why": "The recursion needs only Booleanity, balance, degree and singleton sum. A threshold-score constraint can reject a valid seed and is unnecessary for verification.",
    "compute": "Start with the 70 antipodal signs for the 15-bit distinguished-triple construction at degree seven. Next test 13-bit quintics using three independently rotated four-blocks and a selector (216 signs), or four symmetric triples and a selector (256 signs). Impose one forbidden Walsh equation per subset orbit and the exact integer test T>0, T²>d·2^(2n), where T=Σ_x W(x)f(x). The 13-bit cyclic odd lift, 17-bit quintic and 19-bit degree-nine tables are further symmetry classes. Add the proposed hypercontractive cuts only if a shallow branch test shows they prune beyond the integer constraints.",
    "progress_signal": "A hit needs only the expanded table and its integer transform. An infeasibility certificate excludes exactly the tested orbit family; the bounded real-valued relaxations are not Boolean witnesses."
  },
  {
    "idea": "Test bias-preserving gates at p=1/4 using the sum of absolute coordinate derivatives, not just the diagonal derivative.",
    "why": "Derivatives of opposite signs can cancel in Q′(p). Complementing all fair leaves of a child reverses its derivative without changing its output bias, so the absolute gains can add at every layer.",
    "compute": "For (arity,degree)=(10,3) and (9,4), write g(1_T)=Σ_{S⊆T}c_S with integer coefficients supported on |S|≤d and require every value to be 0 or 1. Impose Σ_S c_S p^|S|=p. Compute Δ_i=Σ_{S∋i}c_S p^(|S|−1); test Σ_i σ_iΔ_i>√d exactly, using one sign pattern per number of negative signs by coordinate symmetry.",
    "progress_signal": "A feasible table above fair two-bit AND leaves has singleton gain (Σ_i|Δ_i|)^k at degree at most 2d^k. A miss excludes only the specified arity, degree and bias."
  },
  {
    "idea": "Merge the unequal-depth proposals into one weighted-support recursion search.",
    "why": "For a balanced gate split into H,L with singleton sums A,B≥0, the slope obeys s_k=A s_{k−1}+B s_{k−2}. The degree bound depends on which inputs occur together in Fourier supports, not just on ordinary degree.",
    "compute": "First enumerate balanced monotone gates on at most six bits and every split. For the positive root λ of λ²=Aλ+B, test λ>1 and |S∩H|λ²+|S∩L|<λ⁴ on every nonzero support. Then try unrestricted eight-bit gates with 2|S∩H|+|S∩L|≤4 and √2 A+B>2. The larger seven-heavy, five-light instance uses budget 4|S∩H|+|S∩L|≤16 and target 2A+B>4.",
    "progress_signal": "One table with strict slack certifies a degree growth bound O(r^k) for some r<λ² while the singleton sum grows as Θ(λ^k). Negative results apply only to the enumerated gates or budgets."
  },
  {
    "idea": "Use exact binomial-threshold feedback as a second-stage fixed-point search.",
    "why": "Thresholding several copies can return the bias to a high-slope region even when the underlying gate has no useful fixed point of its own. No Gaussian approximation is needed for the decision.",
    "compute": "For 12-input quartics, interpolate candidate layer profiles from weights 0,1,2,11,12 and reject nonintegral or out-of-range counts. For each resulting Q and t=1,…,16, form H(p)=Pr[Bin(16,Q(p))≥t]. Isolate interior roots of H(p)−p and test H′(p)²>64. Attempt Boolean lifting only after a strict algebraic hit.",
    "progress_signal": "A realizable profile and certified root give a composite gate of degree at most 64 with slope magnitude above 8. Failure excludes this feedback parameter choice only."
  },
  {
    "idea": "Use junta folding only when a candidate comes with a quantitative approximation guarantee.",
    "why": "This is a way to shrink a witness, not a way to obtain one from a junta-size bound alone.",
    "compute": "For an odd degree-d Boolean f within disagreement ε of a Boolean J-junta, prove Σ_{i∉J}|f̂({i})|≤4dε using squared half-derivatives and Parseval. Fold outside coordinates to tη for a uniform sign vector η. Averaging over η retains the J-singleton sum and gives zero expected new t coefficient; each fold preserves oddness and cannot raise degree.",
    "progress_signal": "If singletonSum(f)−√d>4dε, at least one fold is already an amplifying witness on |J|+1 bits. Without such a margin this gives no exclusion or proof of P."
  }
]
