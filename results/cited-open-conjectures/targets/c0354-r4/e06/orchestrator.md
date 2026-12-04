{
  "action": "deepen",
  "reason": "At slack s=n−p−q=4, shifting reduces the unrestricted problem to 16 middle traces, independently of n. This can test the entire near-tie ray (p,q)=(2k,k), rather than another fixed partition at one parameter.",
  "hypothesis": {
    "idea": "Search for a gain of even one set by enumerating exact error budgets on the middle four coordinates. After left-shifting, encode a set by its middle trace u, its number a of holes in the first p positions, and its number b of ones in the last q.",
    "why": "For sets A,B of sizes r,l, the minimum intersection over their left-shifts is D=max_i(|A∩[i]|+|B∩[i]|−i): keeping A fixed, shift B into the complement of A plus the earliest D positions of A. Both conditions therefore hold exactly when D≥max(p,r+l−n+q). Any witnessing i lies in [p,n−q]. Writing H(u,v)=max_{0≤j≤s}(|u∩[j]|+|v∩[j]|−j), the two tests become a+a'≤H(u,v) and b+b'≤H(u,v)+s−|u|−|v|. The budgets separate, so each nonempty trace can be filled to a rectangle 0≤a≤A_u, 0≤b≤B_u without loss.",
    "compute": "Enumerate omitted traces or integer rectangle budgets satisfying both pair tests, including self-pairs. Score each table by Σ_u L(2k,A_u)L(k,B_u). For s=4 the self-tests give A_u+B_u≤2, so every score is a quadratic in k. Compare each exactly against M=L(2k+4,2)=2k²+9k+11 for every integer k≥1, using quadratic sign bounds rather than a cutoff. For any positive gap, output k and the table and independently recompute the minimum common ones, minimum common zeros, and size from its block types. If none wins, retain the exhaustive table count and exact polynomial comparison as a certificate for this ray."
  }
}
