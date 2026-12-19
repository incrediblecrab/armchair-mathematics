[
  {
    "idea": "Join exactly resonant limbs through inequivalent vertices. Start each limb with a d-edge handle from a hub bearing k leaves to c. In A attach t copies of K₁,ₜ to c by a leaf of each star; in B attach t−1 leaves and one K₁,ₜ by its center. Join a star leaf of B to either the center or an unused leaf of one star in A. Start with (t,k,d)=(2,6,6), n=36; then vary parameters with n=2(d+1+k)+t(t+3)≤199.",
    "why": "This is the cheapest direct test of the unsearched equal-radius regime. The graft responses agree identically: t(x²−t+1)/(x(x²−t))=(t−1)/x+x/(x²−t). The two choices of joining vertex test equal and unequal Perron attachment weights without detuning the limb radii.",
    "compute": "Write P_H=det(xI−A_H). For joining vertices a,b, the tree polynomial is P_A P_B−P_(A−a)P_(B−b). Throughout the list, skip previously settled trees by unrooted isomorphism. For each survivor, Sturm-isolate the largest two roots, counting multiplicity, for T and every C_j=C(j,n−2j), including j=0. Put G_n=min_j g(C_j).",
    "progress_signal": "For root intervals [l₁,u₁],[l₂,u₂], a win requires u₁(T)−l₂(T)<min_j(l₁(C_j)−u₂(C_j)). Record the parameters, joining vertices and intervals. Neither exact resonance nor a tie refutes the conjecture; the logged evidence still favors the comets."
  },
  {
    "idea": "Test every attachment of a nearly broom-shaped doubled branch. On an h-vertex broom, relocate two or three hub leaves, allowing a moved leaf to attach to an earlier one. Join two copies of the resulting H through a new center at corresponding vertices a. Start at h=15, n=31; extend through h=99.",
    "why": "This targets the first untested doubled branch order while staying close to the winning shape. One exact comparison per unrooted H can select the best attachment; there is no need to guess it from the Perron coordinates.",
    "compute": "Set r=ρ(H), X=r+G_(2h+1). Interlacing gives λ₂=r. Some attachment wins exactly when 2 min_a P_(H−a)(X)<X P_H(X), since x−2P_(H−a)(x)/P_H(x) increases above r and vanishes at λ₁.",
    "progress_signal": "A strict inequality identifies a specific winning attachment for certification. Failure at the minimum excludes every attachment of H; if both doubles lose, mixing two equal-order, equal-radius branches cannot rescue them."
  },
  {
    "idea": "Screen equal-radius edge joins of limb order h=15–18, starting at n=30 with distinct rootings of the same unrooted tree. Then bucket nonisomorphic limbs by exact Perron radius.",
    "why": "This systematically extends the order-14 cutoff. Two polynomials per rooted limb give a rigorous screening bound before the more expensive pairwise joins.",
    "compute": "For root a let D=P_(H−a), and let L_H,U_H be the largest roots of P_H+D and P_H−D respectively. Their difference is the doubled-edge gap. Test doubles first. For a common-radius pair, rank-one interlacing gives g(T)≥min(U_H,U_J)−max(L_H,L_J), the length of the overlap of the two intervals.",
    "progress_signal": "Once the doubles lose, discard nested intervals: the mixed gap is at least the inner double's gap at the same order. Only non-nested pairs with overlap strictly below G_(2h) need the joined-polynomial test."
  },
  {
    "idea": "Compensate unequal pendant arms with one movable bridge leaf. On a d-edge bridge put k leaves at each hub and pendant paths of lengths m and m+1 at the left and right hubs. Add a leaf at v_i, with 1≤i<d/2 measured from the left. Start with (k,m,d,i)=(6,2,18,2), n=37.",
    "why": "This low-cost sweep changes the correction without changing the order. The stronger head's excess response is exactly 1/(p_m p_(m+1)), where p_j is the j-vertex path polynomial. At i=m the bridge leaf cancels the leading term of that imbalance, not necessarily the full imbalance.",
    "compute": "For the tree B before adding the bridge leaf, use P_T=xP_B−P_(B−v_i). Test i=m first when admissible, then every other site on the weaker half. Use n=d+2k+2m+3 in the range 35–199.",
    "progress_signal": "Rank sites by the certified gap ratio g(T)/G_n, not by response cancellation. All sites at fixed (k,m,d) reuse P_B and the same comet comparison."
  },
  {
    "idea": "Split one hub's leaves between two sites while keeping the opposite hub fixed. On v₀,…,v_L place k leaves at v₀, b at v_(L−s), and m−b at v_L. Start with (k,m,L)=(7,8,19), n=35, sweeping 1≤b<m and 1≤s<L.",
    "why": "Unlike the excluded symmetric redistribution, this tunes just one limb. The family has only two sweep parameters at a fixed order, and its characteristic polynomial needs only a path recurrence.",
    "compute": "For site leaf counts a_i set K₋₁=0, K₀=1 and K_(i+1)=(x−a_i/x)K_i−K_(i−1). Clear denominators to obtain P_T=x^(k+m)K_(L+1), then isolate its top two roots.",
    "progress_signal": "Retain the best certified (b,s) at each order. A radius mismatch can reject a proposed nodal cut, but cannot reject the tree unless all possible spectral centers are covered; the full polynomial avoids that ambiguity."
  },
  {
    "idea": "Test a stretched bridge before padding a resonant center. Take two copies of a rooted H with r=ρ(H)>2. Instead of spending z≥1 vertices on a third path at their common center, join the roots by a bridge of L=z+2 edges. Seed H with a hub bearing five leaves, two two-edge arms and a seven-edge handle rooted at its tip; z=2 gives n=37.",
    "why": "The stretched tree has strictly smaller gap at the same order. Stretching lowers the symmetric Perron root, whereas center padding raises it. Deleting an interior bridge vertex gives λ₂≥r for the stretch; deleting the padded center pins λ₂=r. A stretch loss therefore settles both candidates.",
    "compute": "With P=P_H, D=P_(H−root), p₀=1 and p_j=P_(path on j vertices), isolate the top roots of p_(L−1)P²−2p_(L−2)PD+p_(L−3)D². If testing the padded tree directly, its exact win condition at X=r+G_n is X−2D(X)/P(X)−p_(z−1)(X)/p_z(X)>0.",
    "progress_signal": "A certified stretch win suffices on its own. A stretch loss also excludes other spare center branches of total order z and radii at most r: among them the endpoint-rooted path minimizes the added response above r."
  },
  {
    "idea": "Test two nearly reflected bridge defects together. Give both hubs k leaves and attach pendant paths at interior sites u,v. Start at n=36 with either an 18-edge bridge, k=7, and arms of lengths 1,2 at sites 8,10; or a 21-edge bridge, k=6, and single leaves at sites 8,12.",
    "why": "The first seed staggers arm lengths at reflected sites; the second staggers sites while keeping the arm lengths equal. In both, the defects can stay near the middle as the bridge grows, unlike a fixed pair of detuned heads.",
    "compute": "For the undecorated comet B and arm lengths j,l, use P_T=p_j p_l P_B−p_(j−1)p_l P_(B−u)−p_j p_(l−1)P_(B−v)+p_(j−1)p_(l−1)P_(B−{u,v}). Sweep short arms and near-middle sites at orders 35–199.",
    "progress_signal": "Track certified gap ratios while increasing the bridge length at fixed defect offsets from the middle. This directly compares length staggering with site staggering without assuming the joining edge is nodal."
  },
  {
    "idea": "Tune general unequal finite limbs with a fixed budget of leaves and two-edge arms. Append handles to rooted heads of orders 5–10. At an interior vertex v of the weaker limb W, spend b=2–5 vertices on b−2t leaves and t two-edge arms; join the handle tips. Start at orders 35–60.",
    "why": "This targets finite-radius resonance rather than the settled half-line matches. It costs more than the structured sweeps because the heads, handles and tuning site must all be chosen, but each budget permits at most three values of t.",
    "compute": "At the stronger limb's radius r>max(2,ρ(W)), exact resonance requires (b−2t)/r+t r/(r²−1)=P_W(r)/P_(W−v)(r). Prioritize the admissible integers bracketing the algebraic solution, then check the remaining integers using the full joined polynomial.",
    "progress_signal": "Record an exact radius match or the smallest certified detuning as a screening result only. The integer nearest resonance need not minimize the joined gap."
  },
  {
    "idea": "Join three brooms at one center, two with handle length a and one with longer handle length b. Each broom has k hub leaves and is rooted at its handle tip. Start with (k,a,b)=(6,4,5), n=35; vary 1≤a<b with n=3k+2a+b+4≤199.",
    "why": "This is a distinct, inexpensive three-limb test, but spending vertices on a third hub makes it a lower priority. The key distinction from a resonant center is that the surviving antisymmetric eigenvalue is not λ₂.",
    "compute": "For broom H_j write r_j=ρ(H_j), P_j=P_(H_j), D_j=P_(H_j−root). For k≥4 each limb has only its Perron root above 2. The increasing secular function x−2D_a/P_a−D_b/P_b has one zero in (r_a,r_b) and one above r_b; isolate these as λ₂ and λ₁ respectively.",
    "progress_signal": "Compare the difference of the two secular roots with G_n. Using r_a in place of λ₂ would overstate the gap and could incorrectly discard a candidate."
  }
]
