[
  {
    "idea": "Search the seven added terms in C_2^r ⊕ C_4 first. Set r=4k−4 for odd k≥3, take (e_i,0),(e_i,1) for every i, and append seven terms (v_j,b_j). The squarefree proposal is a restriction of this search.",
    "why": "Only 128 subset tests are needed per candidate, independent of rank. There is a one-term-short obstruction: append three copies each of (0,0) and (0,1). A 4k-term zero sum would require the numbers selected from these two triples to differ by 4 modulo 8, which is impossible.",
    "compute": "For each subset J of added indices, let w be the Hamming weight of its binary XOR, b its height sum, and t=(4k−|J|−w)/2. Discard J unless t is integral and 0≤t≤r−w. Otherwise J completes to a zero sum exactly when the least residue of −b−t modulo 4 is at most w: the w singleton pairs independently contribute 0 or 1.",
    "progress_signal": "If every J fails, the explicit 8k−1 terms certify N_{4k}=0 and ℓ(G)>k. For an all-rank search, each w is linear in the multiplicities of the 128 possible binary row patterns."
  },
  {
    "idea": "Perturb opposite bases in four blocks in C_3^r, with r=9a+7, a≥0, and target D=2r+1. For block sizes m_j and block sums E_j, use two copies each of e_i and f_i=−e_i+Σ_l B_lj E_l for i in block j, plus the mark Σ_j h_j E_j.",
    "why": "The unperturbed opposite pairs miss D one term short. The four-block search has both a cheap rejection test and a complete test costing at most 2·3^4·2^4 interval checks per candidate.",
    "compute": "Write C=diag(m_j) over F_3 and require det(I−CB)≠0. Reject immediately if (I+CB)s=C(1−h) is soluble: with the mark selected, two terms per coordinate then suffice. Otherwise enumerate mark use z and block f-count residues s. Put d=Bs+zh. Block j permits all even degrees in [0,4m_j] if d_j=0, or all degrees in [m_j,3m_j] otherwise; retain only degrees congruent to 2s_j−m_j d_j modulo 3. Split modulo 6 and add interval endpoints.",
    "progress_signal": "Start at r=7. If no interval sum contains D−z for any z,s, the displayed sequence has length 2D−1 and exactly zero D-term zero sums."
  },
  {
    "idea": "Search a separate binary core in C_2^r ⊕ C_2^h ⊕ C_q, q=2^a≥4. Set t=kq≥2(h+q) for odd k, r=t−h−q, take the r standard pairs with heights 0,1, and append 2(h+q)−1 core terms (0,b_j,w_j).",
    "why": "One core calculation decides every admissible k. A concrete core one term short already avoids the target: put weights +1,−1 on each core basis vector and q−1 of each weight on the zero mask, using weight u=1−2w modulo 2q.",
    "compute": "Test whether a core subset has XOR zero and weight sum q modulo 2q. This is equivalent to a t-term zero sum: its size m is even, and exactly (t−m)/2 whole pairs complete it. For masks supported on three consecutive coordinates, process by window, tracking the active bits and weight residue in at most 8·2q states.",
    "progress_signal": "At full core length, an unreachable final state (zero XOR,q) certifies N_t=0 at length 2t−1. The shorter core is a search seed, not a counterexample."
  },
  {
    "idea": "Merge the three lifted-cube searches in C_q^3 ⊕ C_2^2, q=2^a≥4. Use multiplicities m_{v,b} above v∈{0,1}^3 with binary labels b∈F_2^2, totaling 6q−1. The five-vertex and one-label supports are cheaper restrictions.",
    "why": "All three test the same projected length and coordinate equations. Mixed labels are worth retaining: the proposed q=4 seed with seven multiplicities 3 and one multiplicity 2 cannot work with just one label per vertex, even though it defeats the all-pairs test.",
    "compute": "For each c∈{0,1,2,3}^3 test integer feasibility of 0≤x≤m, Σx=3q, Σvx=qc, and Σbx=0 modulo 2. For the one-label q=4 exclusion, the binary kernel of the columns (1,v,b_v) has dimension at least two and contains a four-vertex support P. Take x=1_P+2·1_Z, where Z is a four-set avoiding the multiplicity-2 vertex with XOR equal to (Σ_{v∈P}v)/2 modulo 2. Such Z exists: among the other seven vertices, seven four-sets have XOR zero and four have each nonzero XOR.",
    "progress_signal": "Try mixed labels at q=4 or the restricted one-label search at q=8. Infeasibility of all 64 systems for one multiplicity table certifies N_{3q}=0; ruling out only the even x does not."
  },
  {
    "idea": "Reduce the binary-bucket construction in C_2^(5q) ⊕ C_q^2, q=2^a≥8, to one nine-variable integer feasibility test.",
    "why": "This has an unusually small exact verifier. Label the buckets by a binary basis and its sum. A 7q-term zero sum cannot take odd counts from all 5q+1 buckets, so it must take a pair or nothing from each. The required 7q/2 pairs are not a multiple of q.",
    "compute": "Use A_u triple buckets of identical height u∈{0,1}^2, totaling 4q−4, and B_j double buckets of heights 0,v_j for j=1,2,3, totaling q+5. Test 0≤s_u≤A_u, 0≤t_j≤B_j, Σs_u+Σt_j=7q/2, and 2Σs_u u+Σt_j v_j=q(c_1,c_2) with integer carries.",
    "progress_signal": "One infeasible tuple (q,A,B,v) certifies N_{7q}=0 at length 14q−2. Conversely, any feasible solution reconstructs actual selected pairs, so it rejects the candidate immediately."
  },
  {
    "idea": "Test two twisted maximal atoms in C_q^3 ⊕ C_2, q=2^a≥8. Put U(e;f)=(q−1 copies of each e_i), f, f+Σe_i. Use S=U(e;f)U(b;f+v), with b=(e_1+A e_2+B e_3+t_1,e_2+t_2,e_3+t_3), A+B odd, 4t_i=0, and 2v=0 in C_q^3.",
    "why": "The odd shear makes one run count uniquely recoverable. This gives a complete test in at most 4096 branches, even at large q; the obstruction for unmarked selections divisible by four is only a preliminary filter.",
    "compute": "Choose a subset of the four marks and residues p_i modulo 4 of the selected b-counts. Let m be its mark count and (d;ε) the mark sum plus Σp_i t_i. Require ε=0. Set y_1=[(m−Σd_i)/(A+B)]_q and x_1=[−d_1−y_1]_q; require y_1≡p_1 modulo 4. Enumerate z_2,z_3 in [0,2q−2] congruent to −d_2−Ay_1,−d_3−By_1 modulo q. Require m+x_1+y_1+z_2+z_3=3q and, for j=2,3, a y_j≡p_j modulo 4 with both y_j and z_j−y_j in [0,q−1].",
    "progress_signal": "If every branch rejects, these 6q−2 terms certify N_{3q}=0 and ℓ(G)>3. A surviving branch gives a target subsequence without expanding the runs."
  },
  {
    "idea": "Replace missing axis terms by copies of six weighted vectors in C_3^r, r=9m+1, m≥1. Use a_i copies of e_i and b_i of −e_i, each at most two, and c_j copies of v_j, totaling 4r+1 terms.",
    "why": "This searches beyond basis changes while retaining the one-term-short odd-length obstruction. After grouping coordinates by (a_i,b_i,v_{1i},…,v_{6i}), only 729 residue profiles are needed.",
    "compute": "For selected correction counts congruent to h_j∈{0,1,2}, discard h_j>c_j. Their possible total lengths are H+3t, H=Σh_j, 0≤t≤Σ⌊(c_j−h_j)/3⌋. On each axis form the lengths x+y with 0≤x≤a_i, 0≤y≤b_i and x−y≡−Σ_j v_{ji}h_j modulo 3. Reject an empty local set. The summed axis lengths form an interval of step two, or step one if any local set contains consecutive lengths.",
    "progress_signal": "For each profile intersect that interval, including its parity, with 2r+1−H−3t. Empty intersections for all 729 profiles certify N_{2r+1}=0."
  },
  {
    "idea": "Use the two-order 4×3 grid in C_q^2 ⊕ C_{q/2}^2, q=2^a≥16. Rows are (d,du) for d=1,2 and u=0,1; columns are 0,e,f in C_{q/2}^2. Search twelve capacities totaling 6q−4.",
    "why": "This support can avoid q-term zero sums even at full witness length. Unlike that preliminary screen, the deciding 3q-term test reduces to intervals with integral-flow certificates.",
    "compute": "In row order (1,0),(1,1),(2,0),(2,1), enumerate j=0,…,3 and b=0,…,6. The row totals must be R=((3−j−b)q+2t,bq−2t,jq−t,t). Enumerate column totals C=(3q−(v+w)q/2,vq/2,wq/2) for v,w≥0, v+w≤6. Require R≥0 and, for every row subset I, R(I)≤Σ_c min(C_c,Σ_{i∈I}M_ic). These cuts are necessary and sufficient and give one integer interval for t.",
    "progress_signal": "An empty integer interval for every margin profile certifies N_{3q}=0. Record the offending bound or cut per profile; the certificate size does not grow with q."
  },
  {
    "idea": "Search six two-label fibers in C_q^5, q=2^a≥8, above 0,e_1,e_2,e_3,e_4,e_1+e_2−e_3−e_4 in C_q^4. Use a_i,b_i<q copies of kernel labels α_i,β_i, totaling 10q−5.",
    "why": "The quotient leaves just 21 profile types for a 5q-term zero sum. This is a fixed-dimensional exact test even when the kernel labels and exponent are large.",
    "compute": "The six counts x_i have residues (t,t,t,−t,−t,−t) modulo q. At t=0 choose five counts equal to q and one zero. For 1≤t<q add q to exactly two least residues. Within each branch test 0≤y_i≤b_i, 0≤x_i−y_i≤a_i, and Σ_i(α_i x_i+(β_i−α_i)y_i)=qz over integers; t can remain a variable.",
    "progress_signal": "All 21 branches infeasible for explicit labels and capacities certifies N_{5q}=0. A feasible branch specifies precisely how many copies of each label to take."
  },
  {
    "idea": "Test ternary chains with one boundary coordinate between blocks. Take m≥2 with m≡2 modulo 3 and r=3m+1. Repeat a 12-term block whose private projection is two copies each of ±x,±y and four zeros, with arbitrary ternary labels on its two boundaries. Add five terms on the two outer boundaries.",
    "why": "Among the local ternary constructions this needs only three transfer states. A single block and five boundary terms specify arbitrarily large candidates, starting with 29 terms in C_3^7.",
    "compute": "Enumerate the 4096 indexed block subsets. For private sum zero and boundary sums (−a,b), add z^length to M[a,b]. For each subset U of the five outer terms with sum (α,β), take [z^(6m+3−|U|)](M^m)[α,−β] and sum. Equivalently, test walks of m edges with edge labels degree−6 and total label 3−|U|.",
    "progress_signal": "A zero coefficient sum certifies N_{6m+3}=0. For a fixed template, integer edge multiplicities with endpoint balances and connected support decide the walk test for all admissible m, without interpreting a finite rank cutoff as exhaustive."
  },
  {
    "idea": "Test the ternary code-block lift in rank r=6m+1, m≥1, with 3∤(4m+1). Let V=F_3^8/W, where W consists of the nine words (u·z) indexed by nonzero z∈F_3^2. Repeat a 24-term template on signed coordinate images in independent V blocks, sharing one ternary tag coordinate, then append five tag-only terms.",
    "why": "This construction distinguishes two genuinely different tests: a nonconstant-height lift can beat the Davenport bound, but only the original sequence with the prescribed target length can refute the conjecture. The nine codewords make the latter test practical.",
    "compute": "Compute the template polynomial P(X,Y) by length and tag sum modulo 3. For each of the nine words, multiply the eight local indexed-subset polynomials requiring the signed multiplicity in each coordinate to equal that word entry modulo 3, then sum over words. With Q=∏(1+XY^{b_j}) for the five extra tags, the exact count is [X^(12m+3)Y^0]QP^m modulo Y^3−1.",
    "progress_signal": "A template and m giving coefficient zero certify a counterexample. For each template, testing sums of m support points of P against the shifted target is exact, since all coefficients are nonnegative."
  },
  {
    "idea": "Merge the block-diagonal and cyclic-band products of two maximal atoms in C_3^r, r≥5 and r≡2 modulo 3. For the standard basis and a second basis F with column sums 1, use two copies of every basis vector and one closing basis sum per basis.",
    "why": "Both constructions have the same exact reduction: coordinate sum is 1 on ordinary terms and 2 on the marks, so a target of length 2r+2 must omit both marks. Repeated small diagonal blocks are cheaper to search than overlapping bands.",
    "compute": "For r=bh and F consisting of h copies of a seed M, enumerate y∈{0,1,2}^b, put x=[−My]_3, and add ∏_i binom(2,x_i)binom(2,y_i) to degree (Σx+Σy)/3 of P. Test [z^((2r+2)/3)]P^h. For a cyclic band of width w, use the same forced x_i and indexed weights in a transfer matrix on the last w−1 digits of y; take the length-(2r+2) coefficient of the trace.",
    "progress_signal": "A zero coefficient at an admissible rank certifies N_{2r+2}=0. The width-four all-ones seed at r=5 instead gives N_12=2490: absence of zero-sum triples is not evidence that the target layer is empty."
  }
]
