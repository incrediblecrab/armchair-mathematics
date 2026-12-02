[
  {
    "idea": "Search the ternary family with only four independent relations first. Let r=3t+1, t≥2, k=2t+1 coprime to 3, and D=3k. Choose s=r+4 spanning columns v_i in F₃⁴. In F₃ˢ/{(a·v_i)_i : a∈F₃⁴}, give the image of e_i multiplicity 2−1_B(i)+3·1_P(i), where b=|B| is 2 or 5 and |P|=k−(8−b)/3.",
    "why": "Only 81 relations can produce a zero sum, regardless of rank. The sequence has length 2D−1, and the search over ranks can itself be bounded exactly.",
    "compute": "For each a, put c_i=[a·v_i]₃ in {0,1,2}, W=Σc_i, and d=#{i∈B∩P : c_i=2}. Reject if c_i=2 anywhere in B outside P. Otherwise the attainable lengths run from W to W+3(|P|−d) in steps of three. Thus the row hits D exactly when W≡0 mod 3, W≥8−b+3d, and 2s−W≥7.",
    "progress_signal": "An explicit histogram failing all 81 rows certifies N_D=0. It suffices to search r≤2107: outside B, replace each column multiplicity H≥18 by 18+((H−18) mod 9). This preserves span, W modulo 3, and both threshold tests, since 8−b+3d≤18. Keep B∩P fixed and reassign the required number of ordinary P flags; after any reduction at least 18 ordinary columns remain, so this is possible. There are 81 ordinary types, each now of size at most 26."
  },
  {
    "idea": "Search paired binary bases with seven marker types, starting at exponent four. Let q=2^a≥4, r=2hq with h≥1, and G=C₂ʳ⊕C_q. Take (e_i,0),(e_i,1) at every site and m_j copies of (w_j,c_j) for j=1,…,7, with 1≤m_j<q and Σm_j=2q−1. The target is M=D=r+q at length 2M−1.",
    "why": "The core has zero sums only at lengths divisible by 2q, whereas M is an odd multiple of q. At q=4 an obstruction is known one term short, and the full seven-marker search has a finite rank cutoff.",
    "compute": "For each of 128 marker parity masks p, compute d=wt(Σp_jw_j). Test 0≤x_j≤m_j with x_j≡p_j mod 2, 0≤b≤d, 0≤t≤r−d, 2t+d+Σx_j=M, and t+b+Σc_jx_j≡0 mod q. Here t counts full pairs and b counts forced singletons using their cyclic-coordinate-one term.",
    "progress_signal": "All 128 branches infeasible certifies N_M=0. At q=4 every m_j=1. A mask of size j passes exactly if t=(r+4−j−d)/2 is integral, r−d≥|4−j|, and d≥[−t−Σp_jc_j]₄. Reducing each of the 128 binary row-type counts H≥4 to 4+((H−4) mod 8) preserves these tests, so r≤1408 covers this entire exponent-four family."
  },
  {
    "idea": "Search rank-two perturbations of doubled ternary bases, filtering out automatic repairs first. For r≥7 congruent to 1 or 7 mod 9, take two copies of each column of I and B=−I+UVᵀ over F₃, plus a marker w. Here U,V have two columns, B is invertible, and the target is D=2r+1 at length 4r+1.",
    "why": "The unperturbed doubled signed basis misses the odd target one term short. There is a cheap exact filter: a marked selection taking two terms per site exists iff (I+VᵀU)t=Vᵀ(1−w) is solvable, where 1 is the all-ones vector. Skip every solvable parameter.",
    "compute": "Start with V=U, UᵀU=2I, w=1+U(1,0)ᵀ; these choices defeat the filter and need only nine row types. For each marker choice ε and checksum t∈F₃², selecting j∈{0,1,2} second-basis copies in row (u,v,w_i) forces x=[j−u·t−εw_i]₃ first-basis copies. Split each row-type multiplicity among the three j values, requiring Σ(x+j)=D−ε and Σjv=t, with sums taken over sites.",
    "progress_signal": "The nine-type seed needs only 18 feasibility tests with 27 nonnegative counts each. Failure of all 18 at explicit multiplicities certifies N_D=0; failure of the two-terms-per-site repair alone does not."
  },
  {
    "idea": "Search two cyclic binary layers in C₂²ᑫ⊕C_q, q=2^a≥4. Give layers c=0,1 lengths 3q−1 and 3q. At site i place up to two copies each of (e_i,c) and (e_i+e_{i+1},c), with multiplicities constant on each of two arcs; fill each layer to length with (0,c).",
    "why": "This starts from a one-term-short obstruction: one copy of every basis vector and q−1 binary zeros in each layer cannot realize the same binary sum in selections of sizes q and 2q. Two-state transfer matrices make the perturbations inexpensive to test.",
    "compute": "Use x,y for the two layer counts. Let A_d be the parity-d part by total degree of (1+x)^{a₀}(1+y)^{a₁} for the local basis multiplicities, and B_d the analogous polynomial for the edge multiplicities. Set T[s,t]=A_{s+t mod 2}B_t. Multiply the site matrices around the cycle, take the trace, and multiply by the two filler polynomials to get F.",
    "progress_signal": "The exact indexed count is Σ_{j=1}³[x^{(3−j)q}y^{jq}]F. A zero at specified arc lengths and multiplicities certifies failure at k=3, since D=3q and the sequence has length 6q−1."
  },
  {
    "idea": "Delete eight signed-axis terms and add nine markers in G=C_q⁵⊕C₃², q=3^a≥9. Start with n_i−1 copies of each sign on every axis of order n_i. The modified length is 10q−1 and the target is D=5q.",
    "why": "Before modification every zero sum has even length. Appending a marker alone always repairs the odd-length gap, because exactly n_i−1 signed terms on each odd-order axis can realize any residue. The deletions test whether that repair can be prevented.",
    "compute": "Let A_i,B_i be surviving positive and negative counts. For each indexed marker subset J, enumerate d_i∈[−B_i,A_i] equal modulo n_i to the negative marker sum on axis i. Put H=Σmin(A_i−max(d_i,0),B_i−max(−d_i,0)) and R=5q−|J|−Σ|d_i|. This choice hits the target iff R is even and 0≤R≤2H, since every number of additional opposite pairs through H is available.",
    "progress_signal": "At most 2¹⁶ interval tests certify a specified parameter, independently of q. Rejection of every choice gives N_{5q}=0; the parity argument before modification is not a certificate."
  },
  {
    "idea": "Test the two-block cross-number construction in C₄ʳ⊕C_n. Let n=2^(2a+1), a≥2, r=(2n−1)/3, and split the axes into nonempty blocks with basis sums u,v. Take three copies each of (e_i,n/4),(−e_i,1), then add 4h+2 copies of (2u+2v,n/2), n−1−4h of (u,n/4), and n−1 of (−v,1), with 0≤h<n/4.",
    "why": "This construction already excludes one whole class of selections at the required length: added terms with zero C₄ʳ projection cannot participate in a 3n-term zero sum. There are only two search parameters per exponent: h and the block size.",
    "compute": "Branch on the selected addition counts A,B,C modulo 4, retaining their bounds. In each block aggregate sites by their local selected counts x,y∈{0,1,2,3}. Require x−y≡−2A−B in the first block and x−y≡−2A+C in the second, modulo 4. With X,Y the totals, impose X+Y+A+B+C=3n and (n/2)A+(n/4)(X+B)+Y+C≡0 mod n.",
    "progress_signal": "Start at n=32. Infeasibility of all 64 fixed-dimensional branches gives N_{3n}=0 at length 6n−2=3n+D−1. Excluding only the zero-projection branches does not suffice."
  },
  {
    "idea": "Merge the Boolean-cube proposals into one multiplicity search in C_q⁴, q=3^a≥9. On the 15 nonzero Boolean vectors choose 0≤m_v<q with Σm_v=8q−4. Start with the restricted case of eight multiplicities q−1 and four extra indexed terms outside those eight.",
    "why": "Every candidate excludes nonempty zero sums through length q, but that does not decide the 4q target. The unrestricted test also allows one successful subsequence to exclude many other candidates.",
    "compute": "For h∈{0,…,4}⁴ solve 0≤x_v≤m_v, Σx_v=4q, Σx_vv=qh over integers. Each solution contributes exactly ∏binom(m_v,x_v) indexed subsequences. When a solution x is found, every candidate m′ with m′≥x coordinatewise can be discarded at this q.",
    "progress_signal": "A multiplicity vector failing all 625 systems certifies N_{4q}=0 at length 4q+D−1. Conversely, a collection of successful x vectors dominating every candidate from below rules out that entire exponent without testing each candidate separately."
  },
  {
    "idea": "Merge the products-of-two-atoms searches around a common exchange test. Start with G=C_n³⊕C₂ for n=2^a≥4 or G=C_n⁴⊕C₃ for n=3^a≥9. With axis orders n_i, take U to consist of n_i−1 copies of each e_i and the mark s=Σe_i; take V=F(U) for an explicit automorphism F and test S=UV.",
    "why": "Both atoms have length D=kn−1, so |S|=2D is exactly the required length. A target subsequence is precisely an exchange that increases U's length by one while preserving its sum. This tests alternative factorizations rather than treating the displayed factorization as an obstruction.",
    "compute": "Enumerate a selection from V by its block counts, length L and sum z. For each δ∈{0,1} indicating removal of s from U, the numbers of basis terms to remove are forced: c_i=[z_i−δ]_{n_i}. Test L−δ−Σc_i=1. The same test applies to a sheared second atom, since only its selected length and sum enter.",
    "progress_signal": "Discard an automorphism immediately if a pair from one atom sums to a singleton from the other: exchange or complementation gives the target. For a surviving explicit F, no hit over all bounded selections and both δ values certifies N_{D+1}=0."
  },
  {
    "idea": "Use one cyclic transfer search for the ternary and quaternary local-block proposals. In C₃ʳ, r=9m+7, use two nonempty runs of four-term adjacent-axis blocks and one five-term defect. In C₄ʳ, r=8m+1 with m≥1, use an eight-site motif of total length 48 repeated m times and one seven-term defect, using e_i, u−e_i, f_i, u−f_i with u=Σe_i and f_i=e_i+e_{i+1}.",
    "why": "Both constructions have length 2D−1 and couple neighboring sites while retaining a small state space. The quaternary complementary-basis core is one term short and has no zero-sum length congruent to 4 mod 8, the target residue.",
    "compute": "Write each term at site i as x e_i+y e_{i+1}+d u, cyclically. Guess t=Σd over the selection modulo the exponent. For every indexed local subset with totals X,Y,H in these three coefficients, add z^{size}w^H to matrix entry (s,Y) if s+X+t=0. Compute [z^D w^t] of the trace of the ordered matrix product with w^exp(G)=1, and sum over t. The ternary two-run case has d=t=0 throughout.",
    "progress_signal": "Zero trace coefficient at a specified motif, defect and rank is the certificate. For a fixed repeating motif, attainable pairs of repetition count and degree form an effectively semilinear set, so a finite scan is not the only way to exclude ranks."
  },
  {
    "idea": "Search tagged 3×4 grids in C_q⁵⊕C₃², q=3^a≥9. Use zero and the coordinate bases of C_q² and C_q³ as row and column labels. Give cell (i,j) a tag h_ij∈C₃² and multiplicity m_ij<q, with total 10q−1.",
    "why": "A q-term zero sum would have to lie in one cell. The 5q test is a separate integral flow problem; it does not rely on decomposing a long zero sum into short ones. Row and column tag offsets can be normalized away because every candidate margin is divisible by 3.",
    "compute": "Enumerate row and column margins qA,qB with ΣA=ΣB=5, A_i≤3, B_j≤2. Enumerate the at most 3⁶ residue tables E with entries 0,1,2, zero margins modulo 3, and ΣE_ij h_ij=0. For X=E+3Y, test nonnegative integral flow with margins (qA−rowsum E)/3 and (qB−colsum E)/3 and cell capacities floor((m_ij−E_ij)/3). Reject negative capacities or margins.",
    "progress_signal": "A negative bound or violated cut for every profile certifies N_{5q}=0. The number of profiles per candidate is bounded independently of q; begin at q=9 with first-row and first-column tags normalized to zero."
  },
  {
    "idea": "Test the single tagged fiber in G=C_q⁵⊕(C₄⊕C₂), q=2^a≥8. Use b₀ zeros, b_i copies of each untagged basis vector, and m_h copies of (u,h), where u=(1,1,1,1,2) and h ranges over 0,f,g,f+g for generators f,g of orders 4,2. Require total length 10q−1.",
    "why": "The tag and quotient constraints meet in just one integer, the selected fiber size t. This makes an exact test inexpensive, although the known obstruction at length 10q−2 does not by itself favor any extension.",
    "compute": "Enumerate residues 0≤r_h≤min(3,m_h) with Σr_hh=0. The possible t are Σr_h+4s for 0≤s≤Σfloor((m_h−r_h)/4). Enumerate carries 0≤j_i≤5u_i, put x_i=qj_i−u_i t and x₀=5q−t−Σx_i, and intersect the progression with all bounds 0≤x_i≤b_i, including i=0.",
    "progress_signal": "All intersections empty gives N_{5q}=0 at the required length, since D=5q. Each intersection is an interval-rounding test. No vanishing parameter is supplied here; ruling out this or any other listed family would not prove the conjecture."
  }
]
