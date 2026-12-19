[
  {
    "idea": "Search all unlabelled trees of orders 18 and 19, the first two orders beyond the paper's verified stable range. Compare across tree shapes without filtering by finite-color specializations.",
    "why": "The paper reports evidence for the conjecture through order 17. A mismatch at four colors does not by itself rule out stable equality. These next orders contain only 123867 and 317955 trees, respectively.",
    "compute": "Define the linear map L(z^k)=1/(1-q^k) for k>=1. For a rooted tree with children S, compute F_T(z)=z times the product of (L(F_S)-F_S(z)); a leaf has F=z. At z=q^c this counts colorings with root color c, so L(F_T)=ps(X_T). Bucket by order and by evaluations at q=3 and 9 modulo 998244353, where no denominator vanishes. For survivors compute N_T(q)=D_n(q)L(F_T) exactly, with D_n=product_{i=1}^n(1-q^i). Edge inclusion-exclusion gives component factors 1/(1-q^k), so D_n clears denominators and deg N_T<=n(n-1)/2.",
    "progress_signal": "Distinct canonical tree codes and one common integer coefficient vector for N_T certify a counterexample. If every bucket separates, the enumeration counts give an exact exclusion at those orders, not just a failed random search."
  },
  {
    "idea": "Regroup four distinct rooted limbs A,B,C,D of the same order r across a central edge. Test r=6 and r=7, giving trees on 26 and 30 vertices.",
    "why": "Let H_AB be a new hub joined to the roots of A and B, and write P_AB=ps(X_H_AB). Joining two hubs excludes colorings where their colors agree. That excluded contribution is identical for all three pairings: at a common hub color every limb sees the same forbidden color. Thus AB|CD and AC|BD collide exactly when P_AB P_CD=P_AC P_BD.",
    "compute": "Precompute P_AB for all unordered pairs from the 20 rooted trees of order 6, then from the 48 of order 7. Compare the three products for each four-limb set by modular evaluation. For each tie, compare the products of the exact integer numerators D_(2r+1) P_AB; their denominators are identical.",
    "progress_signal": "A zero product difference over Z[q], together with the four rooted codes and two pairings, is a certificate. The trees are nonisomorphic because the central edge is the unique edge splitting either tree in half, and its two hubs recover the unordered pairing."
  },
  {
    "idea": "Test caterpillars C_(U·V) and C_(V·U), where U=w, V=w⊙w, · concatenates words, and ⊙ concatenates while adding the two touching parts. Use words of length 2–4 with entries 1–5, endpoints at least 2, and 3 sum(w)>=18; discard pairs equal up to reversal.",
    "why": "An entire part of the edge inclusion-exclusion sum already agrees: select every leaf edge, then cut the weighted spine into intervals. Cutting at the U,V join gives the same two independent interval decompositions in either order. Not cutting there gives the identical merged word U⊙V=V⊙U=w⊙w⊙w. The question is whether the remaining leaf-edge contributions cancel after stable specialization.",
    "compute": "Include all leaf colorings exactly. A spine interval of h vertices carrying b leaves has factor W(h,b)=L(z^h(1/(1-q)-z)^b), where L(z^k)=1/(1-q^k). Sum over cuts of the spine into intervals, multiplying their W factors with sign (-1)^(spine length minus number of intervals). There are at most 1024 cut patterns per composition. Screen by modular evaluations and compute the full D_n-cleared polynomial for survivors, with n=3 sum(w).",
    "progress_signal": "Return w, the two non-reversal compositions, and their common integer numerator if one exists. Agreement of the all-leaf-edge terms is built in and does not count as a hit; a nonzero full difference excludes that parameter."
  }
]
