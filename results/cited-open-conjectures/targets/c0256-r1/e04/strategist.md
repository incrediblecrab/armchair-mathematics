[
  {
    "idea": "At modulus 512, place the missing odds in alternating runs along multiplication-by-3 orbits, so that few omissions are wasted on the same repeated-generator constraint.",
    "why": "The odds form two orbits ±3^i of length 128, and 3^64 = 257 mod 512 exchanges antipodes. To select 2t, the holes must hit both {t,3t} and {t+256,3t+256}. Alternating which antipode is missing along a run of L consecutive antipodal pairs makes at least L−1 distinct values of 2t eligible. This does not impose negation symmetry or antipodal periodicity.",
    "compute": "For each sign s, omit s·3^(a_s+i+64(i mod 2)) mod 512 for 0 ≤ i < L_s. Take L_s ≤ 64, 86 ≤ L_+ + L_- ≤ 95, a_+ = 0 by dilation, and 0 ≤ a_- < 128. This gives 49,280 parameter choices. For each odd mask of weight o, count active unsigned steps by bit operations; reject below ceil((321−o−126)/2). For survivors, fix the odds and solve for exactly 321−o evens, adding a clause forbidding each cube found.",
    "progress_signal": "Record the largest active-step count at each o, even if every mask fails. For any claimed witness here or below, output A explicitly and compute C = Σ_{x∈A} Σ_{y∈H_x} |H_x ∩ (H_x−y)|, where H_x = {z∈A : x+z∈A}. This counts ordered cubes including repetitions; require |A| = 321 and C = 0."
  },
  {
    "idea": "Look for a repairable mod-3 construction: change the excluded ternary phase separately across low binary digits, then delete a small hitting set of residues.",
    "why": "The nonzero classes mod 3 give density 2/3 where reduction mod 3 is a homomorphism. At 512 it is not. A phase depending on the low bits can change which cubes survive a carry; the relevant question is whether those cubes share enough vertices to remove cheaply.",
    "compute": "Write x = 8t+r with r = r0+2r1+4r2 in binary. Test the 81 palettes P defined by t ≠ a·r0+b·r1+c·r2+d·r0·r1 mod 3, with a,b,c,d in {0,1,2}. Each deletion budget D = |P|−321 is between 15 and 22. First try to pack D+1 vertex-disjoint cubes in P. Otherwise solve the hitting-set problem with budget D, lazily adding the distinct vertices of each uncovered cube as a clause.",
    "progress_signal": "A packing of D+1 cubes excludes its palette outright. A hitting set of size at most D gives an explicit candidate after thinning to 321; verify the ordered count rather than relying on the solver's accumulated cube list."
  },
  {
    "idea": "Reverse the search: make only the even layer periodic modulo a small quotient, and allow the odd layer to break that period arbitrarily.",
    "why": "For E = {k : 2k∈A} periodic modulo 32 in Z_256, the size window permits |E| = 152 or 160. All-even cubes can be checked in Z_32, while each selected quotient Schur triple constrains entire eight-element fibers of the odds. Thus this hypothesis has a cheap rejection test without prescribing an odd mask.",
    "compute": "Enumerate cube-free S⊂Z_32 of size 19 or 20 up to odd dilation, keeping only S with at least nine even residues because E needs at least 65 even indices. Set E to its full inverse image. Let n_r count selected odd indices j with j = r mod 32, where 2j+1∈A. For every u,v,u+v∈S and every r, impose n_r+n_(r+u+v) ≤ 8 whenever n_(r+u) and n_(r+v) are positive: otherwise the first pair of fibers realizes every sum in its sum fiber, including one from the second pair, forcing a cube. Require Σn_r = 321−8|S|. For surviving seeds, solve with the actual eight-bit fiber masks and exact cube clauses.",
    "progress_signal": "Report how many quotient seeds admit the required odd weight after the fiber inequalities. A surviving weight profile is not a witness; an exact odd completion is. Exhausting the seeds excludes this even-periodic family only."
  }
]
