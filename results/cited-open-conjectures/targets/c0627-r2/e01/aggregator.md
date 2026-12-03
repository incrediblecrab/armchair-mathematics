[
  {
    "idea": "Search the dyadically twisted 3×4 grid first, starting at q=8; use the punctured 4×4 grid as the untwisted comparison.",
    "why": "One transportation calculation can reject many twists at once. The entire q=4 twisted case can already be discarded: all cell capacities are 3 except one 2. Take a parity table E consisting of two full rows avoiding the deficient cell, and select E+2Y. Any six-cell binary table Y fits the capacities and gives length 20. The twist prescribes five degree parities of Y. Every such prescription is attainable: complete the row and column parities to even totals, then use row degrees (2,2,2) or (3,2,1) and column degrees (2,2,2,0), (2,2,1,1), or (3,1,1,1), permuted to match. All six degree pairs satisfy Gale–Ryser.",
    "compute": "For q≥8 put Q=q/2. Enumerate margins Qa,Qb with sum 5q and the 64 even-row, even-column parity tables E. Test x=E+2Y by integral transportation with capacities floor((m−E)/2) and the residual half-margins. For each E cache the five nonbase margin parities attained by feasible flows. A twist B admits a witness exactly when B E_interior is in that cache for some E. For the punctured 4×4 grid, use margins qu,qv of sum 6q directly, without parity tables.",
    "progress_signal": "An explicit capacity table and twist missing every cache is an exact counterexample certificate when accompanied by deficient cuts for the rejected flows. Conversely, a full 32-syndrome cache for one E eliminates every twist of that capacity table."
  },
  {
    "idea": "Exhaust the nine-point Boolean extension in rank four, beginning at q=9.",
    "why": "This has an unusually small first exhaustive search: 462 choices of five weight-at-least-two columns from the four-cube and only 70 labeled multiplicity profiles per support at q=9, before coordinate symmetries. The four basis multiplicities are fixed at q−1.",
    "compute": "For q=3^n, n≥2, let V contain the five extra columns, with 1≤m_j<q and Σm_j=4q. For each t in {0,1,2,3,4}⁴, test integer b with 0≤b≤m, 0≤a=qt−Vb<q componentwise, and Σa+Σb=4q. These are five-variable systems; each solution selects actual copies. For each V the existence of an m rejecting all 625 systems is also a Presburger condition in q.",
    "progress_signal": "One explicit (q,V,m) rejecting all 625 systems certifies N₄q=0. Projecting the rejection condition onto q and checking the powers of three against its finite prefix and residue cycle can instead eliminate a support for every exponent."
  },
  {
    "idea": "Search odd-length perturbations of the signed axes, prioritizing the rank-five two-diagonal family over the three-column block variant.",
    "why": "The unperturbed signed axes already miss the target 5q only five terms below threshold. This is a fixed-length obstruction, stronger evidence than merely lacking a q-term zero sum. The two-diagonal perturbation still has only two free selection counts after the carries are fixed.",
    "compute": "For q=3^n≥27 use capacities a_i,b_i≤q−4 on ±e_i and c,d<q on 1 and v=(−2,−1,1,2,3), totaling 10q−5. For selected diagonal counts s,t put L=5q−s−t and z_i=qh_i−s−v_i t. Test −b_i≤z_i≤a_i and Σ|z_i|≤L≤Σ(a_i+b_i−|a_i−b_i−z_i|). Enumerate min(0,v_i)≤h_i≤1+max(0,v_i) with odd Σh_i: at most 360 lattice polygons. For the symmetric-axis variant with three columns of block heights (1,a_j,a_j²), minimize the sum of absolute admissible imbalances in each block; if the length parity is wrong, only the cheapest single-axis parity flip need be tested.",
    "progress_signal": "Empty integer polygons for every carry, or infeasibility in all five parity-split programs for the block variant, certifies zero. An integer point is enough to discard the parameter: each axis realizes every length of the required parity between its stated bounds."
  },
  {
    "idea": "Search tagged rectangles by packet deficit: four fibers with deficit one first, then the three-dimensional-kernel family with deficit two.",
    "why": "Independent quotient tags force multiples of q in every fiber, including the zero tag. For rank five the fiber sizes (3q−2,3q−1,2q−1,2q−1) leave just four possible length profiles. This is cheaper than enumerating partitions into packets and does not overcount them.",
    "compute": "At q=2^n≥4, put fewer than q copies at each rectangle corner 0,u_i,v_i,u_i+v_i in fiber i. Compute R_i(j), the set of kernel sums attained by corner counts within capacity totaling jq. With c=(2,2,1,1), test whether 0 belongs to Σ_i R_i(c_i−1[i=d]) for each deficient fiber d. For odd t≥5 tags in kernel rank three, use two sizes 3q−1, two sizes 3q−2 and t−4 sizes 2q−1; convolve the same sets, retaining total deficit only up to two.",
    "progress_signal": "Four sumsets omitting zero certify the rank-five candidate at length 10q−5. In the larger family the exact certificate is absence of zero at deficit two, not absence of a zero-sum packet in a single fiber."
  },
  {
    "idea": "Test parity-split affine simplices by interval arithmetic rather than enumerating shifted multiplicities.",
    "why": "For odd r=k≥5 and q=2^n≥4, the bucket sizes (q,q−1,2q−1,…,2q−1) force a unique allocation at total shift zero. It takes all of bucket 0, whose odd shifted multiplicity contradicts zero shift. The other shifts admit a cheap exact test.",
    "compute": "Use the proposed buckets at v_i and v_i+w_i u with w_0=1, other w_i=±2, and u_0=−Σ_{i>0}u_i for the tag congruence. For each nonzero shift s enumerate bucket totals h_i≡−su_i mod q with Σh_i=rq; there are at most two choices per bucket. The selected shifted count lies in I_i=[max(0,h_i−m_i+b_i),min(b_i,h_i)]. Reject empty intervals; otherwise test whether I_0+2Σ_{i>0}(w_i/2)I_i contains an integer congruent to s mod q. The signed sum inside the factor two is an ordinary integer interval.",
    "progress_signal": "An explicit split for which every nonzero shift fails the interval test certifies N_rq=0. The certificate needs only bucket totals and interval endpoints, not an indexed-subsequence enumeration."
  },
  {
    "idea": "Use one binary carry search for the padded ten-column supports: five-bit vectors, height lifts of the four units and six pairs, and the two-frame generalization.",
    "why": "These are the same decision problem: r zeros and q−1 copies of each of 2r columns at q=2^n. Bounded carries let one fixed support be tested for every exponent, rather than treating success at several small exponents as evidence about larger ones.",
    "compute": "Start the length-and-coordinate carry at (j,0) for 0≤j≤r. For each subset J of columns, add Σ_{g∈J}(1,g) and halve only if every component is even. After n digits accept exactly when the length carry is r; the coordinate carries need not be zero. Start with the rank-five height lifts with odd total height or the ten Boolean vectors with nonzero XOR, then use the same test for columns [I|F] with tridiagonal F.",
    "progress_signal": "An unreachable accepting layer certifies zero at that exponent. A repeated reachable-state set settles all remaining exponents for the support. A witness using no padding zeros at one exponent immediately eliminates all larger exponents by scaling its multiplicities."
  },
  {
    "idea": "Search the signed K₃,₄ support by integral circulation in rank seven.",
    "why": "The natural three-term atoms cannot by themselves produce length 7q for q=2^n≥8. The circulation test accounts for every possible modular carry and has fixed graph size even as q grows.",
    "compute": "Use capacities a_v on e_v and b_ij on −e_i−e_j, all below q and totaling 14q−7. Enumerate 0≤h_v<deg(v), retaining M=q(7+Σh_v)/3 integral. Test a bipartite flow of exactly M units with edge capacities b_ij and vertex throughput in [qh_v,qh_v+a_v]. If throughput is d_v, the forced basis count is d_v−qh_v, so an integral flow has exactly the required group sum and length.",
    "progress_signal": "One violated lower-bound circulation cut per retained carry vector certifies N₇q=0 for explicit capacities. There are only nine network vertices, so the certificate size does not grow with the exponent."
  },
  {
    "idea": "Test Boolean edge supports by exact degree factors: K₆ first, the bridged K₅–K₇ support second.",
    "why": "Deleting one incidence coordinate loses no modular degree constraint at the target length: the total degree is twice the length. K₆ is the cheaper search; the bridge variant adds a genuine parity constraint shared by its two cliques.",
    "compute": "For K₆ at q=3^n≥9, use edge capacities below q totaling 10q−5. Enumerate h∈{0,…,4}⁶ with Σh=10 and test for a multigraph factor with degrees qh using Tutte's inequalities. For the rank-eleven variant, use the bridge once and internal capacities totaling 22q−12. Fix bridge choice z=0 or 1, subtract z from each bridge endpoint's required internal degree, and test the cliques independently. Match attainable clique degree-quotient totals to sum 22 using the same z.",
    "progress_signal": "A violated Tutte inequality for every K₆ profile, or incompatible clique totals for both bridge choices with the excluded factors certified, proves zero exactly. A feasible factor supplies the indexed edge copies for a witness."
  },
  {
    "idea": "Test the periodic ternary thin-layer construction before searching arbitrary cyclic matrices.",
    "why": "It has no free multiplicity or direction search: q=9, r=7 is already a fully specified first object. Its balanced allocation of q terms per site is impossible, and a nine-state preliminary test can sometimes eliminate every exponent at a fixed rank.",
    "compute": "For q=3^a≥9, r=6m+1, use X_i=e_i, Y_i=e_i+e_{i+1}, Z_i=e_i+(1+q/3)e_{i+2}, cycling the thin multiplicity 1 among X,Y,Z and giving the others q−1. First test modulo 3 with thin counts zero, thick counts at most two and length 3r: a witness scales by q/3 since 1+q/3≡1 mod 3. If that fails, set b=1+q/3 and scan residue pairs (u,v): allow local counts x,y,z when u+x+y+z≡0, move to (v+y,bz), and record length x+y+z. Close the cyclic scan by a trace.",
    "progress_signal": "Absence of degree rq in the exact cyclic trace certifies a counterexample; failure of the modulo-three preliminary test does not. Repeated three-site blocks can be powered for larger m."
  },
  {
    "idea": "Search the rank-five mixed-order layer using the four possible lower-order counts.",
    "why": "Here the coordinate-sum congruence constrains the target layer itself. At length 5q the number of selected order-q/2 terms must be jq; the basis capacity excludes j=0 and the required nonzero total of the lower layer excludes j=5.",
    "compute": "For q=2^n≥8 take q−1 copies of each e_i and capacities m_{i,d}<q/2 totaling 5q on 4e_i−2e_{i+d}, d=1,2,3 cyclically. For j=1,…,4 choose edge counts 0≤z≤m totaling jq, and let O_i,I_i be their out- and in-totals. Test carries −2≤t_i≤6 with Σt_i=5+j and require 0≤qt_i−4O_i+2I_i<q. These expressions are exactly the selected basis counts.",
    "progress_signal": "Infeasibility for every retained carry and all four j certifies N₅q=0. A feasible integer edge table reconstructs the whole witness without a second subset search."
  },
  {
    "idea": "Merge the overlapping rank-two atom proposals into a single residue-transfer search.",
    "why": "Both have a cycle with only one shared residue across each boundary. This makes their exact test cheaper than the two-residue transfers for general overlapping frames. The private-coordinate variant additionally excludes taking q terms from every factor.",
    "compute": "For the split atoms at q=3^n≥9, use counts x≤q−1, y≤(q−1)/2, h≤(q+1)/2 on u_i,v_i,v_i+2u_i. A local sum (−a,b) gives transfer a→b at degree x+y+h. Start, for example, at r=4 with every basis matrix having rows (1,1),(1,2). For the private-coordinate construction start at m=3,q=27 and the binary words c_i∈{1,2}: the private coordinate forces all or none of its q carriers. After that elimination each site's two factors again give a transfer on the two neighboring shared coordinates.",
    "progress_signal": "Absence of degree rq in the cyclic transfer trace is exact, with r=2m for the private-coordinate version. A missing balanced allocation or a missing union of whole atoms is not a certificate."
  },
  {
    "idea": "Use the complement test for two maximal atoms plus one short atom; try triangular bases before dense rank-five perturbations.",
    "why": "The whole sequence sums to zero, so a target of length rq is equivalent to a zero sum of length H=r(q−1). The triangular case uses only one preceding column count as state. The dense rank-five parameter M=0 already has a witness and should be skipped.",
    "compute": "For the proposed bases I,F use their two basis-sum marks and the short atom h^[r−3]·(−(r−3)h). Fix mark bits α,β, closing bit γ and 0≤j≤r−3 copies of h. Set c=α1+βF1+(j−γ(r−3))h. For each vector of F-column counts y, the standard-basis counts are uniquely x=[−c−Fy]_q. Test Σ(x+y)=H−α−β−γ−j. Scan one preceding y for triangular F; for dense F in rank five use bounded integer feasibility instead.",
    "progress_signal": "Rejection for every distinguished-term choice proves the complement count, hence N_rq, is zero. Any accepted complement eliminates that parameter exactly."
  }
]
