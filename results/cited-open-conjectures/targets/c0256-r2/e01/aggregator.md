[
  {
    "idea": "Search the whole quotient Z/64 first, then use interval fibers on larger dyadic quotients.",
    "why": "One cyclic interval in each class modulo 32 represents every subset of Z/64. This is an unrestricted search at the first power of two where the proposed odd-density window contains an integer count: 21 odds. Larger searches can merge the modulo-32 interval and Sidon variants with the modulo-16 two-interval and sliding-face variants.",
    "compute": "At q=64 use one Boolean per residue, require exactly 41 selected, and forbid simultaneous selection of the seven subset sums of every 0≤x≤y≤z<64, reduced modulo 64. Coalesce duplicate vertices, not repeated generators. Do not restrict the odd count for this exhaustive test. At larger q, split interval fibers at wraps and fix generator residues and carries. This gives an integer interval J_I for each subset sum of the three fiber coordinates. For total t in J_123, intersect each J_i with t−J_jk. A witness exists exactly when all three intersections are nonempty and t lies between the sums of their lower and upper endpoints.",
    "progress_signal": "A 41-element mask with no selected edge is a counterexample. UNSAT at 64 would exclude every smaller power of two as well: quotient pullback preserves density and cube-freeness. UNSAT for a restricted interval search excludes only that family."
  },
  {
    "idea": "Search dyadic-block/mod-24 masks, starting with one, two, and four blocks.",
    "why": "For each block count, two finite hypergraphs decide arbitrarily large exponents. The four-quarter rounding proposal is a restricted case; there is no need to prescribe 31 odd and 29 even cells before searching.",
    "compute": "Write N=BH with B,H powers of two and H≥256. Select cells (j,a) according to block j and local residue a modulo 24. Put R=H mod 24. For every generator-cell triple, the subset-I label is ((Σj_i+c_I) mod B,(Σa_i−c_I R) mod 24). For total carry 0 or 2 the pair carries are respectively all zero or all one; for total carry 1 use every pair mask. These profiles are attainable: in fifths of H use (1,1,1), (4,4,4), or permutations of (2,2,2), (3,3,1), (4,2,2), (3,3,3), respectively. Rounding to the prescribed residues moves any sum by at most 36<H/5. Forbid each resulting edge and weight each cell by floor(H/24)+1[a<R].",
    "progress_signal": "For each R=8,16, test the smallest allowed H with that remainder and separately test whether more than 15B cells can be selected. These tests are exhaustive for that B: the surplus for a fixed mask is affine in floor(H/24), and has positive slope exactly above 15B cells."
  },
  {
    "idea": "Reduce the antipodal middle-third table search to the single modulus 512.",
    "why": "Restricting doubled antipodal pairs to a sum-free interval prevents every cube with generator N/2. For this particular table family, inserting ignored middle bits cannot rescue a table that already contains a cube at 512.",
    "compute": "Write x=i+8v+8P(h+32e), with P=2^L, i<8, v<P, h<32 and e<2, all nonnegative. Select e by a table F[i,h]; allow doubles only for 11≤h≤20, set F[0,0]={1} and F[0,16]=∅. At P=1 forbid every selected cube edge and require more than 320 selected entries. To justify the reduction, any base witness can preserve its three pair carries and total carry through each inserted bit. Use generator bits 000 for total carry 0 and 111 for 2. For total carry 1, put a single 1 at a common endpoint of the carrying pairs, anywhere if none carry; use 110 if all three carry. The carry update then leaves every carry unchanged.",
    "progress_signal": "A winning table at 512 is already an explicit object. UNSAT there excludes every L in this family, since each base witness extends and the table density is independent of L."
  },
  {
    "idea": "Search one adjustable interval in each canonical residue class modulo 24.",
    "why": "Unlike block masks, these 24 intervals can move their endpoints independently. They retain the mod-3 obstruction away from wraparound while allowing different repairs in each mod-8 class.",
    "compute": "Use A={r+24t: l_r≤t<h_r}, with endpoints restricted to canonical representatives below N. For each generator-residue triple and subset I, try modular carries 0≤k_I<|I| and write Σr_i−k_I N=24d_I+s_I with 0≤s_I<24. Impose l_s−d_I≤Σt_i<h_s−d_I for s=s_I. The one-variable interval test above decides each branch exactly. Search for Σ(h_r−l_r)>5N/8 with every branch infeasible.",
    "progress_signal": "Twenty-four endpoint pairs, N, the exact size, and zero feasible branches certify a win. For a family-wide exclusion, eliminate the endpoints and witnesses in Presburger arithmetic first, then intersect the resulting ultimately periodic set of N with powers of two."
  },
  {
    "idea": "Pin g and 2g and search masks on order-32 translate cycles; reserve order 64 for a second pass.",
    "why": "With g and 2g selected, three consecutive occupied positions in any g-cycle immediately give B₃(g,g,z). A 32-cycle still permits 21 occupied positions, just enough to enter the odd-density window. Periodic masks, phase-break masks, and shifted or dilated masks exploit this same constraint.",
    "compute": "Write N=mg and x=r+gt, 0≤r<g, with m=32 or 64. Choose a mask S(r) with no cyclic 111 and require 1,2 in S(0). Start with S(r) depending on r modulo a small even period, then allow a phase break; at order 64 try the proposed 41-point odd mask rotations. For each low-coordinate triple, put c_I=floor(Σr_i/g). Forbid selecting all seven slots (Σt_i+c_I) mod m in masks S(Σr_i−gc_I). For periodic or interval-indexed masks, equivalent triples can be grouped by solving the prescribed low-residue, interval, and carry inequalities exactly.",
    "progress_signal": "The score is Σ_r|S(r)|. A score above 5N/8 with no selected edge certifies a counterexample; reaching 21 slots on odd cycles alone does not. Exact score upper bounds can retire a mask period before adding phases."
  },
  {
    "idea": "Search normalized adjacent pairs with sum-free starts and isolated odd singletons.",
    "why": "When an odd generator and its double are present, unit dilation can normalize them to 1 and 2. Pair starts P=A∩(A−1) must then be sum-free, and runs of three are forbidden. This construction enforces both conditions before searching the remaining generators.",
    "compute": "Choose an odd unit u and let P consist, in each mod-8 class, of points whose ux mod N lies in a chosen interval inside (N/3,2N/3). Require 1∈P and P disjoint from P+1 and P+2. Add odd interval-selected singletons S outside P+{−1,0,1,2}; take A=P∪(P+1)∪S. Its size is 2|P|+|S|. In the proposed odd-count window, discard |P|≤7N/24: the even count is exactly |P|. In the ux coordinate, split the resulting membership intervals at wraps and apply the exact seven-sum interval test.",
    "progress_signal": "A surviving parameter has already excluded every cube with generator 1. It counts only if its size exceeds 5N/8 and the interval test finds no witness with any generator."
  },
  {
    "idea": "Search the five-parameter CRT bands on the neighboring modulus N−1.",
    "why": "This tests a moving mod-3 exclusion with fewer parameters than independent endpoints. Its first modulus is only 256, and both the size and the effect of modular wraparound are explicit.",
    "compute": "Take N=2^(6k+2), k≥1, m=(N−1)/3. For 1≤x<N set t=(dx+b) mod m, with d a unit modulo m, and f(t)=1[t≥u]+1[t≥v]. Keep row (x−f(t)) mod 3 equal to 1, or equal to 2 with t≥h. Search 0≤u≤v≤m and 0≤8h<m−5; then |A|=2m−h>5N/8. Reject any x with x,2x,3x all selected. For survivors and each a∈A, form D_a=A∩(A−a) and test whether (D_a+D_a)∩D_a is empty, with all operations modulo N.",
    "progress_signal": "Emptiness for every a is an exact certificate: a Schur triple y,z,y+z in D_a is precisely a cube with generator a. Five integers and k reproduce the object; a single Schur triple rejects it."
  },
  {
    "idea": "Merge the Bohr-window proposals into a staged search over unit slopes.",
    "why": "A common unit dilation only relabels cubes. Relative slopes between fibers change additive alignments without changing cardinality. Start with the two parity slopes 1 and 3, then try one free relative unit, then independent units.",
    "compute": "For q=8 or 16 and N=qM, select r+qt when (d_r t−a_r) mod M<L_r, with d_r odd and 0≤L_r≤M. For a generator-residue triple put s_I=(Σr_i) mod q and T_I=Σt_i+floor(Σr_i/q). Test simultaneous integer feasibility of a_s≤d_s T_I−M k_I<a_s+L_s for s=s_I and all seven I, with 0≤t_i<M. At fixed parameters these are linear systems; for slopes 1 and 3 the wrap variables also have constant bounds.",
    "progress_signal": "All q³ systems infeasible and ΣL_r>5N/8 certify the endpoints and slopes. The fixed-slope stage admits an all-exponent Presburger search; do not treat a variable slope times a variable coordinate as Presburger-linear."
  },
  {
    "idea": "Search antipodal XOR sections with a one-point defect.",
    "why": "Every candidate is exactly one point above the bound. Unlike a quotient pullback, the top-bit choice can depend on middle bits, so a cube in the projection need not lift.",
    "compute": "For N=2^(k+6), k≥1, give the 32 low residues multiplicities 0,1,2 totaling 19 on even rows and 21 on odd rows. Leave rows 0 and a nonzero even e empty, then add only e. On single rows choose the top bit by an affine XOR of the even-indexed and odd-indexed middle bits. Enumerate low generator triples and propagate all pair carries, the total carry, and the seven required XOR values over the middle bits. In defect row e require every middle output bit and the top output bit to vanish. The total carry can be 2; it is not binary.",
    "progress_signal": "Zero accepting paths gives an exact certificate at size 40·2^k+1. A path using the defect is a genuine witness and must not be discarded. Alternating transition matrices permit exact checks at larger k."
  },
  {
    "idea": "Test five valuation layers coupled by powers of 3, starting at M=256.",
    "why": "The word constraints eliminate every cube generated by x,x,x while fixing density at 651/1024. At M=256 only two anchors occur, making this a substantially smaller first search than optimizing 64 independent words.",
    "compute": "Take M=2^m, m≥8, N=16M. Write each odd t mod M uniquely as 3^r b with 0≤r<64 and b≡±1 mod 256. Select t by bit r of word W_floor(64[cb]_M/M), with c=1 on positive anchors and a chosen odd unit on negative anchors. Each word has weight 42, ends in 0, and avoids 111. Keep x of valuation j≤4 when 3^(−j)(x/2^j) mod M is selected. For fixed M and unit, map each residue to its controlling bit or to constant false, then forbid the seven-bit selection associated with every generator triple.",
    "progress_signal": "A satisfying word assignment can be verified independently by the D_a Schur-triple test. The word constraints and density calculation alone certify only a repeated-generator obstruction, not cube-freeness."
  },
  {
    "idea": "Escalate from unit-dilated intervals to rank-two progression boxes, testing both retained boxes and deleted boxes.",
    "why": "Independent pitches can alter sumsets beyond what a single slope and interval permit. Deleted boxes can also preserve a known cube-free even layer while varying odd fibers. The additional parameters and larger feasibility systems make this a later search.",
    "compute": "For retained boxes modulo 8, use fiber coordinates a+s(i+dj) mod M with s odd, 0≤i<L≤d, 0≤j<H and d(H−1)+L≤M. For deleted boxes modulo 16, factor M=QH and delete a rectangle in the bijective coordinates t+ai+Qbj mod M with a,b odd, 0≤i<Q and 0≤j<H. For every generator-lane triple assign coordinates to all seven subset sums and enforce the four nonsingleton congruences modulo N. For a deleted rectangle split retained membership into the disjoint cases i≥L or i<L and j≥K.",
    "progress_signal": "Properness gives exact size by adding retained areas or subtracting deleted areas. A parameter table with 8|A|>5N and every congruence branch integer-infeasible certifies a counterexample; full lattice-point counts are unnecessary."
  }
]
