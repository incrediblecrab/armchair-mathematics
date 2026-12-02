[
  {
    "idea": "Test entire hook families with one marked-chain polynomial. Start with (9,8,7,6,5,3,1)/(5,3,1), then the two-column-seam core (16,15,14,8,6,5,3,1)/(9,8,7). Extend to other connected width-≤10 cores with their top-right cell present, skipping the twelve kernels already proved nonnegative.",
    "why": "This has the highest payoff per core: one exact sign test can either rule out infinitely many negative linear coefficients or guarantee a finite counterexample. The positive coefficients in the log do not establish pointwise positivity of an untested kernel.",
    "compute": "Let c(k,j) count strict k-step ideal chains in which the top-right cell first enters at step j. Form K(x)=Σ_{k,j}(−1)^(k−1)c(k,j)binom(k−1,j−1)x^(k−j)(1−x)^(j−1). Translate the core by (r,r), add r cells directly above the mark, and extend the topmost cell p places right. Cutting any vertical join kills the linear term; reversing all r joins gives the rth alternating difference of the horizontal-arm moments. Thus, writing K=Σ_i h_i x^i, the hook has [t]Ω=∫₀¹x^p(1−x)^r K(x)dx=Σ_i h_i(p+i)!r!/(p+r+i+1)!.",
    "progress_signal": "Isolate the roots exactly. If K(a/b)<0 at a rational interior point, set (p,r)=(ka,k(b−a)) and double k until the factorial sum is negative; concentration guarantees termination. Report that hook and sum. If K≥0 on [0,1], discard every hook on that core from the linear search."
  },
  {
    "idea": "Move exactly two widened joins through otherwise one-column joins. Start with (8,6,5,3,1)/(5,2), adding 4–10 rows of length 4. Then use (16,14,12,10,8,6) over each of (3,1), (3), (2,1), adding 3–8 rows of length 3.",
    "why": "The smallest search starts at 32 cells. At fixed row count, adjacent and separated wide joins have the same area and outer width. The three larger caps also have the same bare linear coefficient, 1/48048.",
    "compute": "Translate the cap by (r,r). Working upward, start each row at E−o+1, where E is the right endpoint below, exactly two overlaps o are 2, and the rest are 1. Inclusion–exclude over strict violations of the seam inequalities. A term selecting no edge at any one seam factors there and has zero linear coefficient, leaving only 3×3=9 terms. For m cells, recover their signed total derivative from exact counts at 0,…,m.",
    "progress_signal": "A negative individual term, or a decrease when the wide joins become adjacent, is not a hit. For a negative total, save the assembled endpoints and independently reproduce [t]Ω=Σ_k(−1)^(k−1)c_k/k from strict containment chains."
  },
  {
    "idea": "Clip unequal diagonal triangles from a staircase: N=f+d+g, λ=(N,…,g+1), μ=(f,…,1). Start at (f,g,d)=(4,9,3), then test 3≤f<g≤10 and d=2,3,4. The thin clipped-rectangle proposals are the same family with min(f,g)=1 or 2; retain width ≥11 and test only one dual orientation.",
    "why": "This breaks the symmetry of the recurring clipped-square minimizer while leaving only d free diagonal labels. The 81-cell starting case needs 45 positive evaluations rather than 81.",
    "compute": "Pin the first f diagonal labels to 0 and the last g to t−1. Sum ∏_{i<j}(y_j−y_i+j−i)/(j−i) over the remaining weakly increasing diagonal labels to get Ω(t). Divide out the common factor A(t)=∏_{i≤f, j>f+d}(t+j−i−1)/(j−i). The quotient H has H(0)=0 and degree D=d(f+g)+d(d+1)/2. Compute [t]Ω=A(0)Σ_{s=1}^D(−1)^(s−1)binom(D,s)H(s)/s.",
    "progress_signal": "Report (f,g,d), the exact quotient evaluations, and the negative rational coefficient if found. Positive results test the asymmetric shapes themselves, not merely their difference from a square control."
  },
  {
    "idea": "Make two wide seams share zero, one, or two columns. Above the clipped cap (N,…,f+1)/(f,…,1), use a middle rectangle of width w and a top 2-by-5 rectangle. Start with a one-row middle at (N,f)=(8,2) or (10,3); then use a two-row middle at (14,5).",
    "why": "Lower and upper overlaps b,a∈{2,3} share max(0,a+b−w) columns. A one-row middle makes them share actual cells. Varying w across a+b tests that interaction directly, before paying for longer stacks.",
    "compute": "At each attachment translate the lower shape by the new block height in both coordinates, and overlap the upper block's leftmost columns with the lower block's rightmost columns. Use max(a,b)≤w≤6 on the small caps. Count V(t), fillings weak inside blocks but violating at least one inequality at every seam, counting each filling once. For r seams, [t]Ω=(−1)^r[t]V since every omitted seam detaches a nonempty factor. Interpolate from 0,…,m. The same test covers mixed words of 2- and 3-column overlaps in stacks of 2–4 identical 2-by-5 blocks above (8,6,5,3,1).",
    "progress_signal": "Compare shared-column and disjoint-column cases at fixed cap and overlaps. Certify only a negative signed total, using strict-chain counts on the original weak shape."
  },
  {
    "idea": "Trim unequal numbers of ranks from opposite ends of a clipped square. Keep 1≤i≤N−f, f<j≤N, i≤j, and A≤i+j≤B, where A=f+2+u and B=2N−f−v. Start at (N,f,u,v)=(16,4,1,3); then try other small u<v and N=2f+8 for f=5,6,7.",
    "why": "The cuts leave the complementary family but preserve purity: every maximal chain meets each retained rank. That symmetry makes it cheap to recover all coefficients, not just the linear one.",
    "compute": "Let m be the cell count, h=B−A+1, ε=(m−h) mod 2, and R(t)=∏_{j=0}^{h−1}(t+j). Ranked reciprocity gives Ω(t)=R(t)(2t+h−1)^ε G(t(t+h−1)). Interpolate G from exact Pfaffian counts at 1,…,1+floor((m−h)/2). The starting shape is (16,15,14,13,12,11,10,9,8,6,4,2)/(5,3,2,1), with m=109, h=19 and 46 required counts.",
    "progress_signal": "Test (h−1)!(h−1)^ε G(0) for the linear sign, then inspect the reconstructed polynomial for any negative higher coefficient. Save the endpoints and integer interpolation values for a hit."
  },
  {
    "idea": "Extend two rows together on the seam core: λ=(16+n,15+n,14,8,6,5,3,1), μ=(9,8,7), 1≤n≤32. Reuse the same test for 1≤n≤12 on the periodic cores from 011001 and 100110 repeated two or three times.",
    "why": "One table of two pinned labels serves every tail length at a given label bound. Unlike independent horizontal arms, this retains every column inequality of the new rectangle.",
    "compute": "On each unextended core, count fillings on 1,…,s by labels u≤v at the right ends of rows 1 and 2. Put A=s−v, B=s−u. Each such filling has exactly binom(n+A,n)binom(n+B,n)(1−nA/((n+1)(B+1))) continuations. Sum to obtain Ω_n(s). For the periodic cores take μ=S, λ₀=S∪{6k+1,6k+2,6k+3} in decreasing order, where S is the set of one-positions; increase the two largest parts by n.",
    "progress_signal": "For m cells, the exact target is Σ_{s=1}^m(−1)^(s−1)binom(m,s)Ω_n(s)/s. A negative value with its core, n, and integer evaluations certifies failure; breaking the tie between periodic controls does not."
  },
  {
    "idea": "Cross independently chosen boundaries: let μ be one cut and λ the part-set complement of a different cut ν in [N]. Start at N=16 with μ=(8,3,2,1), ν=(5,4,3,2).",
    "why": "The self-paired controls were tested, but their signs do not determine the crossed coefficient. Equal-area cuts preserve cell count, and complement duality lets each unordered pair be tested only once.",
    "compute": "First use cuts ν(α)_i=5−i+α_i for i=1,…,4, pairing distinct equal-area partitions α,β inside a 4-by-4 square. Then take N=6r+4, r=2,3,4, with cuts given by one-positions of two words of r blocks from {011001,100110} that agree in some blocks and differ in others. Keep connected intervals. Use exact Pfaffian interpolation, or reuse strict-chain tables C_j: for a=floor(k/2), c_k=Σ_η C_a(μ,η)C_{k−a}(ν,η*), where * is part-set complement. Retain disconnected intermediate intervals.",
    "progress_signal": "With D=lcm(1,…,m), test the integer Σ_k(−1)^(k−1)(D/k)c_k. A negative value certifies the crossed shape itself; record μ, λ and all c_k."
  },
  {
    "idea": "Shift content diagonals without changing any diagonal size. Read parts from N=6k+3 down to 1, using U,D,B,E for outer-only, inner-only, both, neither. Start with UUU, then choose k=2,…,5 blocks independently from UUBDED and UUEDBD.",
    "why": "Every word at fixed k has 6+25k cells and the same diagonal-size profile. Swapping B and E changes the alignment of the two boundaries, isolating a feature the repeated-word search did not hold apart from size.",
    "compute": "Start with UUU followed by one block of each type, giving (15,14,13,12,11,10,6,5,2)/(10,9,7,3,2,1). Find the longest chain length h in cells. For m cells interpolate Q(t)=Ω(t)/∏_{j=0}^{h−1}(t+j) from exact Pfaffian counts at 1,…,m−h+1.",
    "progress_signal": "Test (h−1)!Q(0), not the ordering of words by their coefficients. For a negative result, save the word and evaluations and reproduce the counts by transfer between adjacent content diagonals."
  },
  {
    "idea": "Periodically dilate full rank bands. For N=12,13,14, replace odd coordinate indices by singleton blocks and even indices by blocks of size s=2,3,4. With φ mapping each expanded index to its block, keep I≤J and 13≤φ(I)+φ(J)≤B for B=17,19.",
    "why": "These are neither the tested undilated bands nor the tested two-index dilations. Both boundary sums are odd, so each boundary pair has one index of each parity: minimal cells have a common expanded rank, as do maximal cells. The larger expanded diagrams make this a lower-priority search.",
    "compute": "Compute m and the common maximal chain length h in cells. With ε=(m−h) mod 2, interpolate G in Ω(t)=(∏_{j=0}^{h−1}(t+j))(2t+h−1)^ε G(t(t+h−1)) from 1+floor((m−h)/2) exact filling counts.",
    "progress_signal": "A negative (h−1)!(h−1)^ε G(0), or a negative higher coefficient in the reconstructed polynomial, together with (N,s,B) and the integer counts is a certificate. A decline relative to the undilated band is not."
  }
]
