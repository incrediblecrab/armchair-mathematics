[
  {
    "idea": "The first collision may occur at order 18 or 19, immediately beyond the paper's exhaustive stable-specialization check.",
    "why": "The check through 25 vertices concerns four colors, so it cannot exclude a stable collision. Different orders need not be compared: in inclusion–exclusion on monochromatic edges, only the empty edge set contributes a pole of order n at q=1 for an n-vertex tree.",
    "compute": "Stream all free trees at each order. For each rooted subtree U with children V, compute B_U(z)=z∏_V(S_V−B_V(z)) and S_U=Σ_{j≥1}([z^j]B_U(z))/(1−q^j). Indeed, B_U(q^c) counts colorings by weight with root color c, so S_U=ps(X_U). Bucket first at q=3 modulo 998244353, then at q=243 for ties. For survivors compute the full integer polynomial N_U=D_n S_U, where D_n=∏_{i=1}^n(1−q^i): it clears every inclusion–exclusion denominator ∏_C(1−q^{|C|}) over forest components C.",
    "progress_signal": "Two distinct unrooted canonical codes and one common numerator coefficient vector certify a counterexample. Separating all 123867 trees of order 18 and all 317955 of order 19 instead extends the verified range to 19."
  },
  {
    "idea": "A collision on 30 vertices may arise by regrouping four distinct rooted seven-vertex branches across a central edge.",
    "why": "Let H_AB join the roots of A and B to a new hub. Compare the tree joining the hubs of H_AB and H_CD with the pairing AC|BD. Deleting the central edge gives independent halves. The colorings to subtract, where the hubs have equal colors, contribute identically in both pairings. Thus equality reduces exactly to S_HAB·S_HCD=S_HAC·S_HBD, a product identity rather than a collision between individual halves.",
    "compute": "Enumerate the 48 rooted trees of order seven and tabulate the modular stable values of the 1128 distinct-branch halves H_AB using the first recurrence. For each of the 194580 four-element sets of branches, compare all three pairing products. Check any tie by multiplying the exact half-numerators N_H; all halves have the same denominator D_15.",
    "progress_signal": "The central edge is the unique edge giving a 15|15 split, so different pairings of four distinct rooted branches are nonisomorphic. Four branch codes and a zero polynomial N_HAB·N_HCD−N_HAC·N_HBD certify a hit; no product ties rule out this entire switch family."
  },
  {
    "idea": "Search pairs of caterpillars constructed to agree on every contribution obtained by cutting only spine edges.",
    "why": "Use two sets of spine-cut positions: shared positions at multiples of w, and positions offset by either a or b=w−a. Once the cuts at multiples of w are chosen, reflecting the remaining cuts within each resulting interval exchanges the offsets while preserving component sizes. Thus all terms with every pendant edge retained already match in the stable inclusion–exclusion sum.",
    "compute": "Take 5≤m≤9, 2≤a<b≤6, w=a+b and n=mw≤72. Choose S⊆{1,…,m−1} unequal to its reflection {m−s:s∈S}. Define a composition of n by its proper prefix sums {sw:s∈S}∪{jw+a:0≤j<m}; replace a by b in the offsets for its partner. To include pendant-edge cuts exactly, assign each interval of k spine vertices bearing L leaves the weight W(k,L)=(−1)^(k−1)Σ_{h=0}^L(−1)^h binom(L,h)P_{k+h}P_1^(L−h), with P_i=1/(1−q^i). Sum products of W over spine segmentations by prefix dynamic programming, first at the modular test points and then over Q(q) for ties.",
    "progress_signal": "The unequal offsets exclude identical compositions, and asymmetric S excludes reversal. Return (m,a,b,S) and the common full numerator if a pair survives; otherwise the parameter count separated measures exactly how much of this family is excluded."
  }
]
