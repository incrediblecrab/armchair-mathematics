[
  {
    "idea": "Search unrestricted sets in Z/256 first. Require exactly 161 selected residues, exclude 0, and normalize 1 to be selected.",
    "why": "This loses no counterexample at N=256: deleting points preserves cube-freeness, and a 161-point set contains an odd residue that an odd-unit dilation sends to 1. No density-window or mask assumption is needed.",
    "compute": "Use Boolean selection variables and generate cube constraints on demand. For each candidate A and z in A, form D_z={u in A : u+z is in A}. Compute C=sum over z in A and u in D_z of |D_z intersect (D_z-u)|. Any contribution gives generators z,u,v; forbid simultaneous selection of their distinct subset sums. Repeated generators need no exception.",
    "progress_signal": "A 161-residue list with C=0 is a counterexample. A checkable unsatisfiability proof settles N=256 completely, not just a template."
  },
  {
    "idea": "Merge the block, truncated-residue, phase-sector, and repeating order-32 masks into one weighted hypergraph search. Start with the two 96-cell choices (H,D)=(4,24) and (1,96).",
    "why": "Writing x=bL+u, select cells (b,u mod D), with 0<=b<H and 0<=u<L. This can settle infinitely many powers of two with one small graph. The order-32 specialization uses H=32: when L and 2L are selected, each mask down a column forbids cyclic 111, and every 21-point column is one of only 32 rotations.",
    "compute": "For each triple of cells, the output cell for subset I is ((sum b_i+c_I) mod H,(sum r_i-Lc_I) mod D), where c_I=floor(sum u_i/L). For L>12D, all carry profiles are obtained from permutations of (1,1,1),(3,3,3),(1,5,5),(3,3,7),(5,5,5),(7,7,7), divided by 8: rounding each scaled coordinate to its prescribed residue moves any subset sum by at most 3D/2<L/8. For smaller L test carry feasibility directly. Forbid each resulting edge and give cell (b,r) weight floor(L/D)+1[r<L mod D].",
    "progress_signal": "An independent mask of weight greater than 5HL/8 certifies a counterexample. For fixed H,D and large L, the graph depends only on L mod D and each mask's weight is affine in floor(L/D), so a negative result can cover an entire remainder class."
  },
  {
    "idea": "Fix a structured odd layer and optimize over every even residue, rather than guessing even masks. Start at N=1024 with the four phase slips at offsets 0,38,133,342.",
    "why": "In odd-index coordinates modulo 512, rotate by t and split at those offsets and 512. In each arc occupy offsets not divisible by 3. This gives exactly 340 odds and no three consecutive occupied odd indices. Only 301 compatible evens are needed; leaving them unrestricted makes failure informative.",
    "compute": "For each actual generator triple, discard it if an odd subset sum is absent. Otherwise forbid simultaneous selection of its distinct even subset sums. Maximize even occupancy, generating constraints from link witnesses as needed. Use the same solver for odd words built from the proposed 110, 10, and zero runs.",
    "progress_signal": "An explicit rotation and 301 selected evens with zero ordered cubes win. An exact optimum at most 300 excludes every even completion of that odd layer, not merely the proposed four arc masks."
  },
  {
    "idea": "Search unions of short lists of cyclic intervals per residue row, merging the two-gap, antipodal-block, and five-exceptional-fibre proposals.",
    "why": "These have a cheap common verifier. In the antipodal case, selecting N/2 and requiring the doubly occupied residues modulo N/2 to be sum-free eliminates its entire link before searching the other shifts. In the exceptional-fibre case only five intervals vary outside the full and empty rows.",
    "compute": "For z=i+Bt in A, intersect each row with the appropriately shifted row of A to form the rows of D_z=A intersect (A-z), including the carry from adding low residues modulo B. Split cyclic intervals at wraparound. Test whether two link intervals, summed with their row carry, meet a third link interval modulo N/B. Their endpoints are piecewise affine in t, so union the resulting integer ranges to count bad shifts exactly.",
    "progress_signal": "Report interval endpoints, exact size above 5N/8, and zero bad shifts. One bad shift rejects the parameters even when its Schur witness uses equal summands."
  },
  {
    "idea": "Search dyadic coset masks, starting from valuation layers that already forbid every diagonal cube {x,2x,3x}. Include shifted dyadic annuli as a low-parameter variant.",
    "why": "Changing a mask entry changes a whole congruence class, so large moduli need not be enumerated. The proposed five-layer seed has density 651/1024 but contains B3(2,2,3)={2,3,4,5,7}; this gives a concrete constraint for the next masks rather than a reason to retest the seed.",
    "compute": "Represent selected cells as disjoint dyadic cosets, or an annulus as a signed difference of two cosets. For each choice of cells for the seven subset sums, impose the corresponding seven linear congruences on x,y,z. Compute the solution count by Smith normal form and sum with the cell signs. Compute size from the same coset representation.",
    "progress_signal": "Keep the exact size above threshold while eliminating mixed-generator witnesses. Only a zero total congruence count for explicit masks and n certifies cube-freeness."
  },
  {
    "idea": "Merge the Bohr-window proposals as affine interval tests on individual rows. Try eight rows with slopes in {1,3,9} or the near-third slopes reduced by the unit substitution x=3y.",
    "why": "After substitution the near-third slopes become 6d-(-1)^n for d in {-1,0,1}. Both searches therefore have small winding ranges. The sixteen-row construction that blocks B3(16,16,z) uses the same verifier with different slopes.",
    "compute": "Write x=r+Bt and select it when [s_r t+b_r] mod M lies in its row interval, where N=BM and s_r is odd. For each generator residue triple and nonempty I, compute its output row R and low carry c. Impose interval membership on s_R(sum t_i+c)+b_R-Mk_I with integer winding k_I. Test the seven inequalities jointly by exact integer feasibility. For fixed bounded slopes, expanding the winds also permits Presburger elimination over shifts, widths, and M.",
    "progress_signal": "Explicit rows of total width above 5N/8 with every residue-triple system infeasible certify a counterexample. A family-wide negative projection is stronger than testing isolated widths."
  },
  {
    "idea": "Search the 24 rank-two progression boxes, starting with the version whose low- and high-coordinate counts factor before allowing independent shears.",
    "why": "The boxes contain the sharp odds-plus-4-mod-8 example, but a low-digit carry shifts the high interval by the inverse of 3. This permits changes to the extremizer while keeping the cost per candidate independent of the number of represented points.",
    "compute": "Write x=r+8(u+3Bv) modulo 8BH. For each (r,u mod 3), choose a consecutive low block and a cyclic high interval. Enumerate generator labels and low carries c_I. The output high digit is [sum v_i+3^(-1)c_I] mod H. After splitting wraps, count the low and high triples independently using interval bounds on their seven subset sums, then sum products. For sheared boxes retain the joint linear constraints instead.",
    "progress_signal": "Use box areas for the exact size. A first target is 21N/64 odd points and 19N/64+1 even points; it succeeds only if the summed triple count is zero."
  },
  {
    "idea": "Search ternary-colored binary addresses with low-bit shifts and row cutoffs; use disjoint-support cubes as an obstruction already built into the family.",
    "why": "With disjoint generator supports, colors add modulo 3 and some nonempty subset has color zero, hence is omitted. At N=2048, taking cutoff 63 in each nonzero row modulo 32 gives 31 times 42 = 1302 points, above 1280, independently of the five shifts and color weights.",
    "compute": "For low address r let T(r) and W(r) be the sums of its selected bit shifts and weights. Include r+32(T(r)+h) for 0<=h<L_r and h+W(r) nonzero modulo 3. Enumerate three low addresses and h_i mod 3. Reduce each subset sum to its output address, enumerating high-coordinate wraps, then count integer triples satisfying all seven cutoff and color tests.",
    "progress_signal": "Explicit shifts, weights, and cutoffs with zero surviving triples certify the set. Disjoint-support rejection alone does not address overlapping or repeated generators."
  },
  {
    "idea": "Reserve digit-transfer searches for the higher-cost bit-dependent masks. Start with the 256-cell shear, where size is fixed before cube testing.",
    "why": "For Q=8 times 2^k and N=32Q, write x=r+8u+Q(h+8F(u)) modulo N, with F an alternating weighted sum of the bits of u modulo 4. Selecting 161 cells (r,h) gives exactly 161 times 2^k points versus the threshold 160 times 2^k. Unlike plain phase sectors, the high mask depends on the middle bits.",
    "compute": "Fix the three low residues. Read middle bits in parallel, tracking each pair and triple carry and its defect sum F(u_i)-F(u_I), with F(u_i) summed over I. At the top digit test all seven selected cells with the final carries and defects. Aggregate paths with integer weights; alternating weights allow the two-bit transition to be powered. The reflected-index variant instead tracks the XOR-decoded index modulo 3 and its cutoff.",
    "progress_signal": "Zero accepting weight for explicit masks and k is decisive. For mask synthesis, each reachable seven-cell configuration supplies a forbidden edge; a low but nonzero accepting weight is not a certificate."
  }
]
