[
  {
    "idea": "Search the simplex-code quotient first. Start with m=4, n=2^(m−1)=8, I=F₂^m\\{0}, and H=F₂^I/{(u·v)_{v∈I}:u∈F₂^m}. In G=H⊕C₂⊕C_n, use one term per v with H-coordinate ē_v and cyclic weight 1 on basis vectors, n/2 otherwise. Append A,B,C,E copies with (binary,cyclic) coordinates (0,1),(1,1),(0,2),(1,n/2), totaling 4n−m.",
    "why": "The first search is exhaustive with only 4,495 capacity tuples. Every nonempty core selection with H-sum zero is a codeword of length n; its cyclic sum depends only on the weight j of its defining vector u. Thus exponentially many selections collapse to m+1 cases.",
    "compute": "For j=0,…,m set L=3n if j=0 and 2n otherwise. Test 0≤(x,y,z,t)≤(A,B,C,E), x+y+z+t=L, y+t even, and z+(n/2−1)(t−j)≡0 mod n. Fixing the parity of t turns the congruence into a bounded list of values for z−t, leaving integer interval tests.",
    "progress_signal": "At m=4, a tuple failing all five cases certifies N₂₄=0 at length 43, with D=20 and predicted k=3. If every tuple admits a case, that rules out the entire first parameter, not the conjecture."
  },
  {
    "idea": "Merge the signed-axis and diagonal-bridge searches. Start in C₃⁷ with two copies of each sign of e₁,…,e₇, u=Σe_i, and v=Σ(i mod 3)e_i; delete seven occurrences. Next try C₉⁵ with both signs of the axes and of (1,1,1,1,3), capacities at most eight and total length 85.",
    "why": "Both start from an odd target missed by the signed axes. The rank-seven search has only nine bridge residue pairs; the C₉⁵ search has only one signed bridge difference. These are cheaper first cases than the two-bridge variants.",
    "compute": "Condition on bridge residues and their attainable lengths. On an axis with capacities A,B, enumerate d∈[−B,A] in the required residue class. Its exact attainable lengths are |d|,|d|+2,…,min(2A−d,2B+d). Convolve these supports as bitsets, grouping axes with equal slope and capacities. The same test handles two bridges and axes of mixed orders using each axis's own modulus.",
    "progress_signal": "A deletion table for which every bridge case misses 15 certifies N₁₅=0 at length 29 in C₃⁷. The corresponding C₉⁵ certificate misses 45 at length 85. Test support over the integers: a count divisible by 3 is not a zero count."
  },
  {
    "idea": "Test the odd-rank complementary core, starting at r=3, q=8. In C_q^r⊕C₂^(r−1), take q−1 copies each of e_i and 1−e_i with zero tags, then 2r−1 exceptional terms with nonzero binary-valued projections and binary tags spanning F₂^(r−1). Use odd r and dyadic q>2r−1.",
    "why": "The core misses rq exactly: if B counts selected complement terms, cancellation at length rq forces q|B, equality of the two counts on every axis, and hence length 2B. At r=3 only eight exceptional subsets have tag sum zero, regardless of q.",
    "compute": "For each tag-zero subset let s be its size and z its integer projection sum. Enumerate 0≤B≤r(q−1) satisfying (r−2)B≡s−Σz_i mod q. Set d_i=(−B−z_i) mod q and H=(2B+Σd_i+s−rq)/q. Require H integral between zero and the number of positive d_i. If M is the sum of the H largest d_i, a completion exists exactly when Hq−M≤B≤r(q−1)−Σd_i+M.",
    "progress_signal": "An explicit exceptional list failing every interval certifies N_rq=0 at length 2rq−1, where D=rq. The first target is 24 at length 47."
  },
  {
    "idea": "Search products of maximal atoms, starting in C₂⊕C_q³ at q=4. With standard basis h,e₁,e₂,e₃, put f₀=h+(q/2)e₁ and f_j=h+Σ_i A_ij e_i for an odd-determinant matrix A modulo q. In each basis take one order-two generator, q−1 copies of each other generator, and the sum of the four generators. Concatenate the resulting atoms U,V.",
    "why": "At q=4 there are only 86,016 admissible matrices before symmetry reduction. A cheap rejection precedes counting: if two terms of V sum to one term of U, replacing that term gives a D+1 target immediately; the reverse exchange works too.",
    "compute": "Choose a subset of the four order-two and closing occurrences, with sum (b,w). Enumerate the three repeated f-counts y; the e-counts are forced to x=(−w−Ay) mod q. Test b+Σy even and |x|₁+|y|₁+subset size=3q. For the ternary atom-pair variants use the same exchange identity: with an optional extra term w selected ε times, test σ(X)−σ(Y)=εw and |Y|−|X|=K−D−ε for X⊆U,Y⊆V. The proposed low-rank perturbation needs nine syndrome states; the local stencil needs only a four-site window.",
    "progress_signal": "A matrix failing all 16 marked-subset cases certifies N₃q=0 at length 6q−2. At q=4 that is N₁₂=0 at length 22, with D=11."
  },
  {
    "idea": "Merge the periodic ternary twist searches, starting with nearest-neighbor cycles in C₃⁷. At site i use four terms s_j e_i+b_ij e_(i+1), s=(1,1,−1,−1), and append w. Begin with the type word ABCABCE; then extend to (ABC)^aE with a≡2 mod 3, range-two cycles, or opposite triangular twists.",
    "why": "All test the same near miss at r≡7 mod 9: the untwisted core excludes the odd target 2r+1, but any appended w alone repairs it. Nearest-neighbor twists cost three carry states, versus nine for the range-two or triangular variants.",
    "compute": "For ε=0,1, a site subset J gives a transition u→Σ_J b_ij of weight z^|J| when u+Σ_J s_j+εw_i=0 mod 3. Take the trace of the ordered matrix product and extract degree 2r+1−ε. For range two, track the two pending residues. For triangular twists, track the forward and backward sums instead, setting the incoming forward and outgoing backward boundary sums to zero rather than taking a trace.",
    "progress_signal": "Both coefficients must vanish for the same motif and rank. This certifies N_(2r+1)=0 at length 4r+1. For a fixed repeating motif, finite-automaton length and weight pairs are effectively semilinear, so an all-ranks exclusion is also possible."
  },
  {
    "idea": "Perturb the two-weight construction in C_n⊕C_q⁴⊕C₂⁴, n=2q, starting at q=4. Use first coordinates 1 and 2 for high and low terms. Include one high/low pair per binary basis tag. Other high tags are 0,e₁,…,e₄,(1,1,1,1); low tags are 0,−e₁,…,−e₄,(1,1,−1,−1). Their twelve capacities total 6n−9.",
    "why": "There is an exact near miss at length 6n−2: use n−1 of each zero tag and q−1 of each signed axis, without diagonals. A 3n-term zero sum needs high and low counts differing by at least n, but axis cancellation and the zero-tag caps bound the difference by n−1.",
    "compute": "Enumerate the low count jn for j=0,…,3 and the number z=0,…,4 of whole binary pairs. For the remaining capacity-bounded counts x,y require Σx=(3−j)n−z, Σy=jn−z, and Σ(x_i u_i+y_i v_i)=0 mod q in the four tag coordinates. This is exact bounded integer feasibility; using integer representatives, each coordinate carry lies in [−6,6].",
    "progress_signal": "A capacity table making all 20 layer/pair cases infeasible certifies N_(3n)=0 at length 6n−1, with D=3n. The known one-short table is a control, not a counterexample."
  },
  {
    "idea": "Search the square-fibre transportation model in C_(2h)²⊕C_h², starting at h=4. Over each vertex v=00,10,01,11 use three kernel tags c_v+(0,e₁,e₂), with c₁₁=e₁+e₂ and other offsets zero. Row caps are (2h−1,h−1,h−1), and total multiplicity is 12h−4.",
    "why": "Every admissible table excludes length 2h. The nominal first case h=2 can already be dropped: all capacities are forced, and four terms from each of 00,10,01 can have respective kernel sums e₁,e₂,e₁+e₂. Together they give a 12-term zero sum.",
    "compute": "For target 6h let t be the count over 11. Enumerate I,J=0,…,3 and P,Q=0,…,12. Required row totals are (6h−2h(I+J)+t,2hI−t,2hJ−t,t); the last two column totals are hP−t,hQ−t, with the first fixed by the total. Require nonnegative margins and all integral transportation cuts R(A)−C(B)≤Σ_{v∈A,j∉B}m_vj. Each tuple leaves one integer interval for t.",
    "progress_signal": "At h=4, a table with all intervals integer-empty certifies N₂₄=0 at length 44, with D=21. A feasible flow gives the selected multiplicities directly."
  },
  {
    "idea": "Test two cyclic fibres in C_n⊕F₂^(2n−1), starting at n=8. Split the binary space into shared H=F₂⁵ and two private spaces of dimension n−3. In fibre i of cyclic coordinate i, take eight shared terms F_i and one triple (e,e+u,e+v) per private basis vector, using at most three pair types per fibre.",
    "why": "Each fibre has only 3n−1 terms, so a 3n-term zero sum must split n versus 2n. After private cancellation the exact comparison takes place in a shared space of just 32 elements.",
    "compute": "Build L_i(t), the bitset of shared sums for t selections with private sum zero, for t=n,2n. Enumerate the subset of F_i. Each used private triple supplies two terms and a sum in P={u,v,u+v}. For each type distinguish zero, one, or at least two used triples: the respective sumsets are {0}, P, and span(u,v). Check the required number of triples against the sum of the corresponding multiplicity intervals.",
    "progress_signal": "Explicit fibres with both L₀(n)∩L₁(2n) and L₀(2n)∩L₁(n) empty certify N_(3n)=0 at length 6n−2. The bitsets themselves are a compact certificate."
  },
  {
    "idea": "Test fifteen exceptional terms against the paired core in C₂^(16h)⊕C₈. Write r=16h, m=r+8=D. Use (e_i,0),(e_i,1) for every axis and append fifteen terms (v_j,w_j).",
    "why": "The core misses m because m/2 whole pairs have cyclic weight 4 mod 8. There is also a weight-independent rejection filter: any feasible exceptional subset forcing at least seven single pairs already allows every cyclic residue.",
    "compute": "For each of the 32,768 exceptional subsets J compute d=wt(⊕_{j∈J}v_j), W=Σ_{j∈J}w_j, and c=(m−|J|−d)/2. Skip unless c is an integer in [0,r−d]. A completion exists exactly when the least residue of −W−c modulo 8 is at most d. Repeated coordinate rows of the fifteen tags need only be stored by multiplicity.",
    "progress_signal": "First discard tag tables by the d≥7 filter. A surviving table and weights for which every feasible subset fails the residue test certify N_m=0 at length 2m−1."
  },
  {
    "idea": "Search two cyclic lifts per quotient point in G=(C_q³⊕C_(q/2)²)⊕C_q, starting at q=8. Above V={0,e₁,…,e₅,u=Σe_i} take A_v copies of lift δ_v and B_v copies of lift δ_v+1, with δ_u=q/2 and all others zero. Total length is 10q−6.",
    "why": "Most parameters are capacities, but only one selected quotient count remains free after fixing the coordinate carries. The half-period offset distinguishes selections with the same length and quotient sum.",
    "compute": "Let x_u=t, x_i=j_i ord(e_i)−t, and x₀=5q−t−Σx_i, with 0≤j_i≤5q/ord(e_i). Enforce 0≤x_v≤A_v+B_v. The attainable numbers of +1 lifts fill [Σmax(0,x_v−A_v),Σmin(x_v,B_v)]. Test whether it contains hq−(t mod 2)q/2 for some h=0,…,5. At fixed carries and parity this is an integer interval test in t.",
    "progress_signal": "A capacity table with no admissible interval certifies N_(5q)=0 at length 10q−6, with D=5q−5. Failed quotient lifts individually are not sufficient."
  },
  {
    "idea": "Merge the graph degree-factor searches. Start with K₆ labelled by the generators of C_(3q)³⊕C_q² and one zero vertex, q=3. Each edge contributes its endpoint sum; use multiplicities below the edge element's order totaling 23q−5. Reserve the K₇ variants for a second pass.",
    "why": "This searches for a cut obstruction rather than another signed-axis obstruction. K₆ costs at most 729 cuts per degree demand versus 2,187 on K₇, although the multiplicity search is still substantial.",
    "compute": "For target 12q enumerate degree demands f=q b with 0≤b_i≤12, Σb_i=24, and 3|b_i on the first three vertices. Discard demands exceeding available degrees. For every remaining demand use Tutte's factor test: for disjoint A,B compute Δ=f(A)−f(B)+Σ_{v∈B}deg_(H−A)(v)−τ, where τ counts residual components C with f(C)+|E(C,B)| odd. A demand is impossible exactly when some Δ<0. The same test applies to the seven-vertex proposals after changing the orders, degree sum, and caps.",
    "progress_signal": "A multiplicity table plus one failed bound or negative cut per demand certifies N₁₂q=0. At q=3 the concrete target is 36 edges out of 64, with D=29."
  },
  {
    "idea": "Test repeated Fano blocks in C_n⊕(F₂³)^(5n/2), starting at n=4. Each private block contains the seven nonzero binary vectors with cyclic tags from one of three templates. Choose template multiplicities totaling 5n/2 and delete one specified point from a block of the third type.",
    "why": "A full block has only sixteen binary-zero choices, making verification cheap. It ranks below the other block searches because the packing obstruction excludes only one way to reach 9n, and the cyclic tag search has many parameters.",
    "compute": "Form P_i(X,Y) from the empty set, seven lines, seven complements, and full block, weighting each by X^(size)Y^(tag sum). For the punctured block retain only choices avoiding the deleted point. Multiply the block polynomials with their actual multiplicities over the integers modulo Y^n−1, truncating X above 9n.",
    "progress_signal": "Explicit templates and multiplicities with coefficient [X^(9n)Y⁰]=0 certify failure at k=9. The first case requires N₃₆=0 at length 69, with D=34."
  }
]
