[
  {
    "idea": "Test the fused-edge weighted-path switch. Let C(w) join fresh rooted copies of A and B along the word w. Hang B from the fourth root of C(ABAAB), versus A from the fourth root of C(BABBA).",
    "why": "The forced-equal-color terms at the hanging edge cancel with every internal gadget coloring included. This removes the specific failure mode of the earlier weighted-path lifts and leaves a cheap product test.",
    "compute": "Write S_T=ps(X_T) and N_T=D_n S_T for n=|T|. Start with 2<=|A|,|B|<=9 and |A|+|B|>=8. Test S_B S_C(ABAAB) - S_A S_C(BABBA). For equal piece order a, first require Phi_(5a) to divide N_A-N_B; both five-block chains have the same scaled pole at a primitive (5a)-th root.",
    "progress_signal": "A zero product difference is worth certifying with distinct canonical unrooted codes and equal full integer numerators. No such pair is reported; the exhaustive evidence distinguishes all trees through order 21."
  },
  {
    "idea": "Test the explicit double-star trade that already realizes a nonzero specialization-kernel difference on one cut layer.",
    "why": "Unlike a search for a hypothetical kernel relation, this starts with one at order 33. If D(a,b) joins the centers of stars of orders a,b, splitting its center edge replaces p_(a+b) by p_a p_b, with ratio p_a+p_b-1 after specialization.",
    "compute": "Attach three D(a,b) modules to a hub by their a-centers. Compare ((9+t,2),(6+t,3),(7+t,5)) with ((6+t,5),(7+t,2),(9+t,3)), initially for t=0,...,12. The module orders and pooled daughter orders agree. Use the rooted recurrence to screen the full trees of order 33+3t, then compare N_T exactly on ties.",
    "progress_signal": "At t=0, cutting all hub edges and one center edge can give component orders (1,2,9,9,12) only on the first side, yet the specialized sums on the full specified layer agree. The new signal is equality after restoring every layer."
  },
  {
    "idea": "Use one cyclotomic sieve for moving a path, an arbitrary rooted graft, a bundle of leaves, or a bundle of two-edge paths between inequivalent sites.",
    "why": "One polynomial per host and site pair screens every graft shape of every sufficiently large total size. There is no need for a path-length cutoff or a separate asymptotic argument for repeated limbs.",
    "compute": "For an m-vertex host H and sites u,v, let b_d z^d be the highest nonzero term of B_(H,u)-B_(H,v). Attaching rooted pieces J by separate edges multiplies this difference by the product of S_J-B_J before applying L. If the pieces total t vertices and R=d+t>m, the scaled difference at a primitive R-th root is (-1)^t b_d there. Factor D_(m-d)b_d. Try hosts of orders 8-15 and the 17-vertex three-copy fork host.",
    "progress_signal": "Test all sizes with m+t>=22 and R<=m, then only sizes supplied by cyclotomic factors Phi_R. An identically zero rooted difference bypasses the sieve: find a graft giving distinct unrooted codes. A cyclotomic factor alone is not a collision."
  },
  {
    "idea": "Search the five-block switch with a freely chosen middle gadget C: compare ABACB with BABCA, joining consecutive roots.",
    "why": "This differs from the fused-edge construction: the same C appears on both sides and can be selected to solve a determinant equation. Equal masses force agreement through one omitted internal gadget edge, beyond the layer that rejected the earlier lifts.",
    "compute": "Take distinct rooted A,B of order m=4,...,7 and rooted C of order 2m. Write a,b,c for their messages and K(f,g)=L(f)L(g)-L(fg). The full difference is K(a,c)K(b,ab)-K(a,ab)K(b,c). Precompute the factors independent of C and screen this expression without dividing by any factor.",
    "progress_signal": "A modular tie identifies a particular C for exact testing. A zero determinant after clearing D_(6m), together with distinct unrooted codes, certifies the pair."
  },
  {
    "idea": "Solve directly for two hub branch inventories whose first formal discrepancy is the known degree-seven kernel K.",
    "why": "Taking a truncated logarithm makes the multiplicities linear unknowns. This targets a nonzero kernel difference rather than repeating the six-leaf skeleton search that found none.",
    "compute": "For each rooted order-8 type U form F_U(t)=sum_W t^(8-|W|) X_(U-W), with W empty or connected and containing the root. Seek two inventories of equal size 3<=m<=12 whose difference d satisfies sum_U d_U log F_U = c t^7 K modulo t^8, c nonzero. Use formal power sums here: K=(3p_1^4+p_2^2)p_3-4p_1^3 p_2^2.",
    "progress_signal": "A bounded integer solution gives distinct order-(8m+1) trees with a provably different seven-vertex complement layer that specializes equally. Test their full N_T; infeasibility closes the stated inventory range."
  },
  {
    "idea": "Screen variable-length bridge switches by factoring the difference of four half-tree specializations.",
    "why": "For a fixed inventory, a single small polynomial can exclude infinitely many bridge lengths. This tests separated hubs, not the adjacent bundle swaps already screened.",
    "compute": "Let H_AB be a hub with rooted limbs A,B. Start with A,B,C,D the four rootings of P7. Compare H_AB joined to H_CD by a d-edge path with H_AC joined to H_BD. Put h=15, r=h+d-1, and G=S_HAB+S_HCD-S_HAC-S_HBD. For d>=2, the scaled difference at a primitive r-th root is (-1)^(r-1)G there: components containing both hubs cancel by the pooled limb inventory.",
    "progress_signal": "If G is nonzero, build trees only for factors Phi_r of D_h G with r>h. If G is zero, the sieve gives no restriction. In either case only a full numerator identity for nonisomorphic trees counts."
  },
  {
    "idea": "Find a short integer dependence among specialized tree functions, then realize it by subdividing selected hub attachments.",
    "why": "Unlike prescribing K, this lets exact linear algebra choose the kernel relation. Its cost is controlled chiefly by the size of the integer coefficients, which determine the orders of the realized trees.",
    "compute": "For s=12,...,15 find integer vectors d with sum d_H=0 and sum d_H N_H=0 but sum d_H X_H nonzero among s-vertex trees. Delete a leaf from each H and root the remainder at its former neighbor. Attach |d_H| copies to a hub; subdivide the positive attachments on one side and the negative ones on the other. Try inequivalent deleted-leaf choices for the shortest relations first.",
    "progress_signal": "Subdivision adds exactly t^s X_H to that limb's complement polynomial. A relation therefore realizes the desired cancellation at complement size s. For m=sum max(d_H,0)>=2, compare full numerators at order 1+(2s-1)m."
  },
  {
    "idea": "Merge the four-bit parity-bin trades into one search, starting with distinct rooted five-vertex limbs and then using cut-matched rerootings.",
    "why": "Even and odd bins agree on every prescription of at most three coordinates. After factoring the contributions of limbs increasing away from their bins, this matches all colorings with at most three local minima. Equal-half rerootings can also force agreement through seven internal limb cuts.",
    "compute": "Pair eight of the nine rooted order-5 types into four bit choices: 945 inventories up to coordinate permutation and bit flips. Attach the eight bins of each parity to a hub. For word w compute M_w=z product_i(S_U-B_U) using its four chosen limbs; compare L(z product_w(L(M_w)-M_w)) across parities. The first search has order 169. For the cut-matched variant, join two copies of P_s at an end and a second vertex, using the two joining endpoints as root choices for s=3,4,5,6.",
    "progress_signal": "Screen the unrestricted value, not just the four-source or eight-cut layer: different layers can cancel. The unique hub recovers the labeled bin inventories, so a full numerator tie has a direct nonisomorphism check."
  },
  {
    "idea": "Reduce the binary-tip mask proposals to a quarter-tree message test before constructing the large decorated hosts.",
    "why": "The masks compare XX|YY with XY|XY. At each fixed root color and real 0<q<1, the difference is a Cauchy-Schwarz determinant with positive weights on allowed half-root colors. Thus a collision requires proportional allowed-color messages for quarters X and Y. Their equal orders and equal leading coefficients force those messages to be identical.",
    "compute": "At depth four use quarter masks X=1100 and Y=1010; at depth five use X=0xc0 and Y=0x88. For each proposed gadget pair, compute S_X-B_X(z) and S_Y-B_Y(z) exactly. This also handles the 25-vertex lifted gadgets without first computing the order-431 or order-831 numerators.",
    "progress_signal": "One unequal message coefficient rejects the mask pair despite its delayed cut discrepancy. Only identical quarter messages justify constructing the full trees and recording their canonical codes and common numerator."
  },
  {
    "idea": "Decorate the order-26 matching-polynomial twins with independently placed exceptional cell rootings.",
    "why": "Deletion-equivalent cell roots preserve the matching tie for every placement. This provides freedom to alter the other layers, though it starts at order 286 and guarantees less cancellation than the higher-ranked trades.",
    "compute": "Use the three-hub cores with link lengths (1,1) and (leaf,two-edge-arm) counts ((1,3),(3,3),(3,2)), versus (1,2) and ((3,3),(3,3),(0,2)). Make a cell from three P3 copies, with ends x and middles y, linked by y1-u-x2 and y2-v-x3. Identify each core vertex with cell root u or v. Start with at most two v exceptions per side; compute rooted-recurrence fingerprints once per marking and compare across cores, not just across equal exception counts.",
    "progress_signal": "A cross-core tie in the full specialization, rather than in the matching polynomial, merits exact comparison of D_286 S_T and the two unrooted codes."
  }
]
