[
  {
    "idea": "Repair the freely extended Fano-dual near miss with two line pencils chosen for its failed interval.",
    "why": "This is the cheapest search starting from both desired numerical signs: the eight-point base class has (V,Q)=(81,−2). The missing condition is nefness, and the failed cut identifies which pencils can change it.",
    "compute": "Use top height 8 and proper heights 3·1[3⊆F]+2·1[12⊆F] in bit masks, overriding 15,29,108,158,204 to five. Add sU_L+tU_K, where U_J(F)=1[J⊆F] and neither line is contained in 15,29,108,158. Start with point sets L={1,6}, K={2,7}. The cut becomes 15≤12+2(s+t). Four Chow/LLPP evaluations at {0,1}² determine V and Q because both pencils square to zero. For s=0,1,2, project all interval constraints onto t and intersect with the two numerical inequalities.",
    "progress_signal": "An integer t≥0 with V≥1 and Q≤−1, not merely s+t≥2. Save rational masses for every interval and independently recompute the inverse-bundle Euler characteristic. The base class itself is not a counterexample."
  },
  {
    "idea": "Mix two matching frames on PG(4,2), merging the one-copy and two-copy translate searches.",
    "why": "Nefness is automatic, and one mixed degree decides bigness for every positive coefficient pair in a frame orbit. The known negative value Q(2B)=−1 supplies an arithmetic control, not a violation.",
    "compute": "On the even-weight subspace of F₂⁶ let B have top height 3, height 2 on H_i={x_i=0}, height 1 on P_ij={x_i=x_j} and R_ij=H_i∩H_j, and zero elsewhere. Enumerate g∈GL(5,2) modulo the frame stabilizer on both sides. Discard g if deg((B+gB)⁴)=0: all mixed degrees are nonnegative. Otherwise test nB+k·gB for k=1,2 and every integer n≥1. Swapping frames covers 2B+n·gB. Since B⁴=0, four exact LLPP values determine each cubic-or-lower Q(n).",
    "progress_signal": "An integer in an exactly isolated negative-sign interval gives a big class. Report g, k, n, the exact degree, and matching witnesses added after transporting the second frame."
  },
  {
    "idea": "Add two distinct line pencils to the full PG(4,2) matching class 2B.",
    "why": "This also starts nef with Q=−1, but tests a different source of volume: the mixed term involving both pencils can survive even when neither axis is big.",
    "compute": "Enumerate unordered line pairs L,K up to coordinate permutations. For D=2B+sU_L+tU_K compute V and Q at (0,0),(1,0),(0,1),(1,1). Both are affine in each variable separately. If V(1,1)>0, every integer point with s,t≥1 is big. Write Q(1+i,1+j)=A+Ci+Dj+Eij: it is negative somewhere on i,j≥0 exactly when at least one coefficient is negative. Check each axis separately using its affine V and Q.",
    "progress_signal": "An explicit orbit representative and integer twists with positive degree and negative Q, or an exact exclusion of the entire quadrant for that orbit. Nef witnesses are sums of the matching and pencil witnesses."
  },
  {
    "idea": "Repair the rank-six binary pencil ray at the interval [3,271] rather than repeating the excluded one-pencil search.",
    "why": "A second pencil supported in 271 but in neither cover of 3 pays the known one-unit deficit. Each remaining one-parameter test costs only two exact score evaluations.",
    "compute": "Use the dual of (1,x), x=0,…,7 in binary order, followed by (0,001),(0,010). Set T=764, L=5 and z(F)=2(|F∩T|−1)₊+1[F∈O]+sU_K(F)+tU_L(F). Start with K=cl(260), then test rank-two K⊆271 with 3∨K=271. Use O={15} first, then the orbit of 15 fixing T,L. The named cut has slack s−1. Test s=1,2 with t unrestricted and nonnegative; for the singleton O also fix t=0,…,8 and leave s≥1 unrestricted. Project the rational interval system and intersect with the affine V≥1 and Q≤−1 constraints.",
    "progress_signal": "An integer in the projected interval with the corresponding mass witnesses. An empty interval excludes a whole ray without a twist cutoff."
  },
  {
    "idea": "Change the eight-point Fano extension so that two obstructing hyperplanes coalesce.",
    "why": "This targets the incidence behind the rejected Fano divisor while keeping the lattice small. Neither the old obstruction nor the old scores transfer to the new matroid.",
    "compute": "Extend the XOR Fano plane on the line {1,6,7} by point 8, then dualize. Masks 15 and 29 now close to 31. Set a=8, start proper heights at u·1[3⊆F]+v·1[12⊆F] for u,v∈{1,2,3}, and fix z(31)=z(158)=5. Vary the other rank-three and rank-four heights containing mask 12 from 0 to 6. First impose z(31)+z(62)+z(94)+z(158)≤8+3z(30), using the four covers of 30. Compute interval feasibility, quartic degree and LLPP Euler characteristic on the new lattice.",
    "progress_signal": "A complete integral height table passing the new four-cover cut and all other intervals, with newly computed V>0 and Q<0."
  },
  {
    "idea": "Test signed offsets from the PG(4,2) matching ray by cubic interpolation and one nefness projection per offset.",
    "why": "These perturbations change lower-flat heights without requiring a whole extra nef summand. Unlike the proposed fixed-Q profile at a=8, they are not ruled out by its line cap: outside H₁∩H₂∩H₃ a point lies in at most two of H₁,H₂,H₃,{x₁+x₂+x₃=0}, so that profile would require 20−4z≤2(8−z), or line height z≥2, where only 1 is allowed.",
    "compute": "Write b for the half-matching heights above. First test nb+min(b,b∘g), n≥0, for g(x)=x+x₃(e₁+e₂), then other transvection orbits. Separately test 2mb+f_S+f_T−uU_S−vU_T, m≥1, with S=R₁₂, T=R₁₃ or R₃₄, f_S(F)=(|F∩S|−1)₊/2 and u,v∈{1,2,3}. For each offset, four exact evaluations give V and Q because the matching direction has fourth power zero. Project all interval constraints onto the parameter; the feasible set is upward closed because B is nef.",
    "progress_signal": "An integer common to the nef parameter ray and the exact sign windows V≥1, Q≤−1. Neither taking a minimum nor subtracting U_S is itself a nefness certificate."
  },
  {
    "idea": "Use the eight-plane parity trade on the rank-four Vámos matroid.",
    "why": "The trade lowers Q by a known amount without changing any line sum B_L. It therefore preserves the aggregate line-to-top cuts that defeated earlier candidates, while leaving the other interval tests genuinely open.",
    "compute": "Choose three legs, label each 0,1, and give their eight transversal triple planes midpoint height b. Add one on even triples and subtract one on odd triples. For 6≤a≤12 and 2≤b≤a−4, vary the other integral heights subject to final maximum plane height ≤a−3. The exact score shifts are V=V₀−24b and Q=Q₀−4(b−1). Screen by V₀≥24b+1 and Q₀≤4(b−1)−1 before solving the interval systems.",
    "progress_signal": "A traded class, not just a midpoint, with rational interval witnesses and agreement between the rank-four score and a direct inverse-bundle Euler calculation."
  },
  {
    "idea": "Perturb the uncapped four-mark binary spike along a square-zero common-line pencil.",
    "why": "The log's height-one exclusion does not apply: at common-line height three the four demands exactly fit. Signed hyperplane changes give a much smaller first search than enumerating every remaining spike height.",
    "compute": "Write p_i=e_i, q_i=e_i+(1,1,1,1,1,1), P=cl{p₁,p₂}. Form F_i by adjoining to P the pairs {p₃,p₄}, {p₅,p₆}, {q₃,q₅}, {q₄,q₆} and closing. Test z=tU_P+Σ_i U_Fi+s·1[F=H]+u·1[F=K] for distinct hyperplanes H,K up to the configuration stabilizer and s,u∈{−2,−1,0,1,2} not both zero. Project all interval constraints onto t≥0. Since U_P²=0, Chow and LLPP values at t=0,1 determine V and Q on the entire ray.",
    "progress_signal": "An integral t in the feasible sign interval. The unperturbed t=3 simplicial sum is a nef control, not the proposed violation."
  },
  {
    "idea": "Split one Witt pentad before attempting simultaneous relaxations.",
    "why": "This split has exact jumps (ΔV,ΔQ)=(194,3) and preserves total demand over the distinguished triple. It gives a numerical filter before any expensive search on the relaxed lattice.",
    "compute": "Use the rank-five ternary Witt matroid represented by the eleven powers of an order-eleven element in F₂₄₃. Choose a pentad H and triple R⊂H. Give H height 5, R height 3, all lines height zero and the other triples in H height zero. For 5≤a≤12 vary outside triple heights through 3 and unchanged hyperplane heights through a. Keep old rows with V≥−193 and Q≤−4, without requiring old nefness. Relax H; give the two new four-point hyperplanes containing R height 4 and the other three height zero.",
    "progress_signal": "A surviving row whose relaxed lattice has all-interval witnesses and independently recomputed absolute V≥1, Q≤−1. The jumps alone do not certify the signs."
  },
  {
    "idea": "Test disjoint central matchings in the rank-four inversive plane over F₂₅.",
    "why": "The exterior height-two line can miss every pair of the distinguished matching, and the maximum plane has six points. This avoids two specific earlier exclusions. The surface score is a cheaper first test than enumerating complete height tables.",
    "compute": "Take planes to be the PGL₂(F₂₅)-images of T=P¹(F₅), with θ²=2. The central pairs coplanar with K={θ,−θ} are {∞,0},{1,2},{3,4}; those for X={1+θ,1−θ} form the disjoint translate. Use a=h+2, b_T=h, 3≤h≤8, c_X=2, c_K∈{0,1}, and zero on other noncentral lines. Also test exterior pairs with the same translated matching. Through each central pair i, exterior increments b_H−c_i must be nonnegative and total at most two. Let δ_i indicate a double increment. Screen for Σ_i binom(c_i+δ_i−1[i coplanar with X],2)>binom(h−1,2), with polynomial binomials.",
    "progress_signal": "A negative surface score that survives the full rank-four cubic and every interval LP. Retain it only with the explicit heights, positive degree and an independent LLPP value of −χ([L_D⁻¹])."
  }
]
