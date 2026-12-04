[
  {
    "idea": "Start with the mixed-order family that needs only q residue checks per sequence. Take G=C_q^r⊕C_d^s, q=2^a≥8, d=q/2, with r,s positive and even. Use the coordinate generators and two extra terms u=Σe_i+Σf_j and v=2Σ(−1)^i e_i+Σ(−1)^j f_j. Give basis terms the same multiplicity within each order and sign class.",
    "why": "Only six multiplicities are searched, and checking one profile costs O(q) arithmetic operations regardless of rank. Here D=1+r(q−1)+s(d−1), k=ceil(D/q), and the required length is kq+D−1. Skip power-of-two k: lifting each term g to (g,1) in G⊕C_(kq) gives a 2-group with Davenport constant kq+D−1<2kq, forcing a zero sum of exactly kq terms.",
    "compute": "For each reduced u-count 0≤x<q, the reduced v-count is forced to be y=[(r+s−1)x]_d, where brackets denote least residues. The required basis counts are [−x−2(−1)^i y]_q and [−x−(−1)^j y]_d. Reject counts exceeding capacity. Let R be the total reduced length and P,Q the numbers of remaining whole packets of sizes q,d. The row succeeds iff kq−R=iq+jd for some 0≤i≤P, 0≤j≤Q.",
    "progress_signal": "Start at (q,r,s)=(8,2,2): D=21, target 24, sequence length 44. Six explicit multiplicities and eight failed rows would be a complete counterexample certificate. None is supplied by the proposals."
  },
  {
    "idea": "Search the eight signed cube vertices with private pairs in G=C_q^(2q+1), q=2^a≥4. Put s=2q−3 and split off coordinates u and C_q^3. Take q−1 copies each of e_i and u−e_i on the s private axes, plus A_x copies of u+x and B_x copies of −x for x∈{0,1}^3. Require A_x,B_x<q and Σ(A_x+B_x)=8(q−1)+1.",
    "why": "The target is D=(2q−1)q at length 2D−1. Concentrating q−1 copies of each sign on 0 and the three unit vertices gives a verified obstruction just one term short. The private axes can be eliminated completely.",
    "compute": "Starting from {(0,0)} in C_(2q)⊕C_q^3, for each vertex x add all shifts d(1,x) with −B_x≤d≤A_x. A D-term zero sum exists iff (q,0) is reachable. Indeed, the private terms must come in pairs; any successful imbalance vector uses Σ|d| signed terms and can be padded to D by the available private pairs.",
    "progress_signal": "At q=4 the entire reachable-set table has only 512 states per layer. A profile of total cube multiplicity 25 whose final layer omits (4,0) certifies failure at target 28 in a 55-term sequence."
  },
  {
    "idea": "Search inverse pairs on a basis plus one weighted diagonal in G=C_q^5⊕C_3^2, q=3^a≥9. The diagonal is (1,2,4,5,7;1,−1). Use A_i positive and B_i negative copies of each direction, both below its order, totaling L=10q−1. A second version in C_q^5 uses two diagonals, the all-ones vector and (1,−1,2,−2,3), with L=10q−5.",
    "why": "Both targets are 5q. Saturating the basis inverse pairs misses every odd zero-sum length and falls short of L by just one term in the mixed group, five in the homocyclic group. Test the one-diagonal version first.",
    "compute": "Enumerate the diagonal imbalances. Each basis imbalance d_i is then forced modulo its coordinate order and has at most two representatives in [−B_i,A_i]. For the full imbalance vector, the attainable lengths are exactly the integers of parity Σd_i between Σ|d_i| and L−Σ|A_i−B_i−d_i|. Test whether 5q belongs to any such interval.",
    "progress_signal": "At q=9 the mixed case needs at most 17 diagonal values and 2^7 basis branches per value. An explicit length-89 profile with 45 absent from every interval certifies ℓ(G)>5."
  },
  {
    "idea": "Merge the one- and two-twist ternary searches. In C_3^r take two copies of each e_i, the terms −e_i+a_iU and −e_i+b_iV, and one final W. First use U=V at r=3h+1, h≥2; then try independent twists at r=9d+1, d≥1, with at most six distinct coordinate types (U_i,V_i,W_i,a_i,b_i).",
    "why": "The target is m=D=2r+1 at length 2m−1. The untwisted sequence without W misses m by parity, but appending W alone always repairs it: choosing two terms per coordinate realizes −W. The twists test the part of the construction that can actually break this completion.",
    "compute": "Fix the W-selection bit ε and total twist coefficients H,J in F_3. Selecting the two twisted terms at coordinate i with bits y,z forces exactly [y+z−HU_i−JV_i−εW_i]_3 basis copies. Accumulate length and the coefficients (a_i y,b_i z), accepting only totals (m−ε,H,J). With U=V track just one combined coefficient. Repeated coordinate types can be processed by counting how many rows use each of the four bit pairs.",
    "progress_signal": "The first one-twist test is r=7: six terminal cases decide whether a 29-term sequence misses length 15. The first six-block two-twist test is r=10, with 18 terminal cases."
  },
  {
    "idea": "Search 16-vertex cube profiles, starting with G=C_(2q)^2⊕C_q^2 at q=2^a≥2, then G=C_q^4 at q=3^a≥9. The respective (target m, sequence length L) pairs are (6q,12q−4) and (4q,8q−4). In the latter family restrict each vertex multiplicity below q.",
    "why": "The first mixed group has only 64 elements. In the ternary-power family every profile already avoids q-term zero sums, and profiles with at least 2q available complementary pairs can be discarded immediately because those pairs give length 4q.",
    "compute": "For profile M, seek integers 0≤x_v≤M_v with Σx_v=m and Σv_i x_v=n_i h_i, where n_i is the coordinate order and 0≤h_i≤floor(m/n_i). There are 784 carry vectors in the mixed case and 625 in the homocyclic case. Reuse every feasible selection x across the search: any surviving profile must have M_v<x_v for at least one vertex v.",
    "progress_signal": "At q=2 search for 20 terms missing length 12. A witness needs the 16 multiplicities and an empty target layer in a length-by-group reachability table. Conversely, selected patterns that cover every admissible profile exclude that parameter exactly."
  },
  {
    "idea": "Merge the odd- and even-modulus complementary-pair searches in C_q^5. Take q=2^a≥8 or 3^a≥9, u=(1,1,1,1,1), v_i=e_i for i≤5, and v_6=e_1+e_2. Use A_i copies of v_i and B_i of u−v_i, each below q, totaling L=10q−5.",
    "why": "Both versions have target 5q and a five-terms-short obstruction. The choice e_4+e_5 in the odd-modulus proposal differs only by permuting coordinates. One exact test handles both without dividing by two modulo q.",
    "compute": "Loop over the total number Y of selected complementary terms, 0≤Y≤5q. Their signed imbalances must satisfy d_6≡−3Y and d_i≡−Y−(v_6)_i d_6 modulo q. Enumerate representatives in [−B_i,A_i], at most two per direction, and require Σd_i=5q−2Y. The complementary counts range independently from l_i=max(0,−d_i) to u_i=min(B_i,A_i−d_i); accept iff all intervals are nonempty and Σl_i≤Y≤Σu_i.",
    "progress_signal": "The first targets are 40 at length 75 and 45 at length 85. An empty table over Y and its bounded branches certifies the exact zero count for either modulus."
  },
  {
    "idea": "Use a single forced-residue search for the maximal-atom products. For coordinate orders n_i let U consist of n_i−1 copies of each e_i and one h=Σe_i. Test U·M(U) for automorphisms M of C_q^3⊕C_2 (q=2^a≥4) and C_3⊕C_q^4 (q=3^a≥9). In C_q^4 for q=3^a≥9, test U·M(U)·g·(−g) with an invertible sign matrix M and g≠0.",
    "why": "The first two targets are D+1, so a target subsequence is precisely an equal-sum exchange between the atoms that gains one term. The general automorphism search includes the more restricted mixed-ternary matrix proposal. In the last version the extra pair brings the sequence to the required length for target 4q.",
    "compute": "Choose bits α,β for h,Mh, second-basis counts 0≤y_i<n_i, and the extra-pair bits if present. Let w be the selected extra-pair sum. First-basis counts are uniquely x_i=[−α−(M(y+β·1))_i−w_i]_(n_i). Test total selected length against 3q, 4q, or 4q respectively. The product of the basis binomial coefficients gives the indexed weight of each success.",
    "progress_signal": "Start with q=4 in C_4^3⊕C_2: only 128 second-basis vectors are needed per bit choice. A matrix for which no choice has length 12 certifies failure on 22 terms."
  },
  {
    "idea": "Use cyclic transfer matrices for the bounded-width ternary constructions. Start with the three-state version: r=4t, t=9j+4, and four repeating rows of multiplicities in {0,1,2} totaling 16 per period on (e_i,−e_i,e_i+e_(i+1),e_i−e_(i+1)). Append the all-ones vector.",
    "why": "The target 2r+1 is Davenport’s constant, and only the incoming residue from the preceding site matters. The same method applies to the squarefree width-three binary motifs at r≡7 mod 9 with 27 states, and to the circulant two-basis construction at r=3^a with 3^b states for stencil width b.",
    "compute": "Fix the global singleton bits. For each local selection, require its contribution plus the pending residue to clear the current coordinate modulo 3. Pass its remaining contributions forward and weight the transition by z^(selected length) times its indexed multiplicity. Extract the target coefficient, less the selected singletons, from the trace of the ordered matrix product. For a fixed repeating motif, closed-walk length and weight pairs are effectively semilinear, so all admissible ranks can also be decided exactly.",
    "progress_signal": "For the three-state pilot, t=4 gives r=16 and target 33 at length 65. Both singleton-bit coefficients must vanish. A positive coefficient rejects that motif at that rank, not at every rank."
  },
  {
    "idea": "Test transportation tables by integral cuts. The cheaper fixed-margin version takes q=2^a≥8, h=q/2, G=C_q^4⊕C_h^2, and a 4×4 table M of total 10q−6 with entries below q. Cell ((a,b),(c,d)) represents (a,b,c,d;ab,cd) for binary a,b,c,d.",
    "why": "The 5q-term condition depends only on row and column margins. Each margin must be h times a nonnegative four-vector of sum 10 whose entries have the same parity. There are exactly 76 such vectors, independent of q, and failures have short certificates.",
    "compute": "For each margin pair R,C in actual term counts, test R(I)−C(J)≤M(I,Jᶜ) for all row and column subsets I,J. Integral max-flow makes these cuts sufficient as well as necessary. The odd-modulus 4×6 variant uses cells (±e_i,±f_j) in C_q^2⊕C_q^3, q=3^a≥9, total 10q−5 and caps below q; enumerate margins of total 5q with opposite-label differences divisible by q, then use the same cuts.",
    "progress_signal": "At q=8, a 74-term table and one violated cut for each of the 76² margin pairs certify absence of a 40-term zero sum. One feasible flow instead supplies an explicit selection and rules out the table."
  },
  {
    "idea": "Test the mixed-order C_27 residue construction in G=C_3^r⊕C_9^s⊕C_27, with r+4s=27h, k=2h+1 not a power of three, and m=27k=D. Use two copies of (e_i,9), eight of (f_i,3), and 26 of (0,1). Add B_j copies of (u_j,27/o_j), where o=(3,9,27,27), o_j u_j=0 and ΣB_j=m.",
    "why": "The sequence has length 2m−1. Despite its potentially large rank, the exact test has only 19,683 residue tuples; the order classes couple through the last coordinate rather than requiring enumeration of the whole group.",
    "compute": "Enumerate 0≤ρ_j<o_j with ρ_j≤B_j. The least coordinates of −Σρ_j u_j give the forced basis counts; let X,Y be their totals on the order-three and order-nine axes. Force c=[−9X−3Y−Σ(27/o_j)ρ_j]_27 copies of (0,1). Test whether m−X−Y−c−Σρ_j is payable with at most floor((B_j−ρ_j)/o_j) packets of size o_j. Largest-first payment is exact because 3 divides 9 divides 27.",
    "progress_signal": "The first proposed pilot is (r,s,h)=(6,12,2), target 135 at length 269. Explicit added columns and capacities with zero payable tuples certify failure; repeated coordinate rows need only be tallied once."
  },
  {
    "idea": "Search repeated full and punctured Fano packets in G=(C_2^3)^r⊕C_q, q=2·4^a≥8, r=(2q−1)/3. In h summands use all seven nonzero binary vectors; in the others omit (1,1,1). Give each packet type a fixed cyclic label map into {0,1,2,3}, and append t_j copies of (0,j) totaling 2q−h.",
    "why": "The group has D=3q−1 and the sequence has length 6q−2. The binary parts can be solved once per packet type: there are only 16 and 8 zero-XOR subsets, including the empty ones.",
    "compute": "For every zero-XOR subset record its size and its integer label sum. Use nonnegative counts of those choices totaling h and r−h for the two packet types, and tail counts between 0 and t_j. Require total size 3q and total label sum cq. Only c=0,…,9 need be tested.",
    "progress_signal": "At q=8, five packets suffice. Label maps and tail capacities for which all ten integer systems are infeasible certify a 46-term sequence missing length 24."
  },
  {
    "idea": "Test odd-weighted cuts of triangle-expanded prisms as a squarefree alternative. Take n=4^a≥4, b=(2n+1)/3, and replace each vertex of C_b×K_2 by a triangle. With c_e the edge columns of a binary cycle-basis matrix, use terms (0,c_e,(w_e+1)/2) for odd w_e modulo 2n, plus (e_i,0,0),(e_i,0,1) on 4n−2 private axes.",
    "why": "This gives 14n−1 terms in C_2^(6n)⊕C_n with D=7n. A selected edge set J cancels the binary columns exactly when it is a cut. It extends to target length 7n exactly when Σ_{e∈J}w_e≡n mod 2n: this forces even |J|, and the required (7n−|J|)/2 private pairs are available.",
    "compute": "Use the 64 assignments of side bits to a prism column as states. For each pair of successive states, accumulate the crossing weight of the six triangle edges, rung, and two forward rails modulo 2n. Close the walk cyclically and test whether residue n is reachable. Boolean reachability suffices; complementary side assignments do not affect absence.",
    "progress_signal": "Start with n=4, a triangular prism before expansion. An explicit assignment of 27 odd edge weights whose closed-walk table omits residue 4 modulo 8 certifies a squarefree 55-term sequence missing length 28. Checking weights is cheap; searching the weight assignments is the main cost."
  }
]
