[
  {
    "idea": "Search the five-rank gap at n=53 and n=38 with only one interior rank to rule out.",
    "why": "The reported evidence favors the conjectures; no nonexempt counterexample is known here. This is the cheapest proposed certificate that could refute both claims at a prime length. Every nonconstant first word ends in 1, so its rank is 1 or 2 modulo 4. In the proposed family c ± 2^j with 2^(j+1) dividing c, this eliminates every j except 1.",
    "compute": "Let F(t) mean that no rotation of g(t) has rank below t. Solve for c divisible by 4, with 0 < c−2 < c+2 < 2^(n−1), satisfying F(c−2), F(c+2), and not F(c+1). The other interior ranks, c−1 and c, are excluded modulo 4. Try c ≡ 32 modulo 64 first, then all remaining c. At n=38 exclude only predecessors whose primitive root is shorter than 38 and has odd weight.",
    "progress_signal": "A hit needs just c, the two endpoint rotation-rank lists, and one lowering rotation for c+1. The endpoint Gray words differ in exactly two bits; equal weight parity and distinct necklaces make their minimum rotational distance exactly two as well."
  },
  {
    "idea": "Merge the proposed n=53 zero-gap searches into one complete tail, testing only the insertions into a known one-bit list.",
    "why": "The thresholds with minimum odd zero-to-zero spacing 13, 15, or 17 are nested inside the threshold 11. The larger tail contains 2,119,680 nonconstant necklaces, but only 22,528 insertions can disrupt the one-bit order. No predecessor at this length is exempt.",
    "compute": "Use T=341·2^43. A minimum is at least T exactly when every odd cyclic zero-to-zero spacing is at least 11: a shorter odd spacing first lowers the rank prefix, while a shorter even spacing raises it. Since the spacings sum to 53, one or three are odd. The one-odd minima are 01^10 followed by 21 pairs (u_i,1); their suffix rank digits are (h_i,1−h_i). Increasing binary h orders all 2^21 words with one displayed flip per step. Enumerate the three-odd cyclic compositions, minimize their ranks, and merge them into this list. Also query the greatest minimum below T to test the entrance.",
    "progress_signal": "Require 22,528 distinct three-odd ranks: anchoring at an odd spacing gives 3·22,528 = binom(12,2)·2^10. Test every merged pair touching an insertion and the entrance pair. A rank XOR that is not a suffix of ones refutes displayed adjacency; compute all 53 relative distances before claiming graph failure."
  },
  {
    "idea": "Run the complete minimum-rank DAG check at n=38, then at n=43.",
    "why": "These are the first unchecked composite length and the next prime after the reported complete n=41 run. A complete check covers ordinary predecessors as well as the periodic and near-periodic seeds targeted by narrower searches.",
    "compute": "Build a DAG accepting nonconstant ranks t only if t ≤ rk(ρ^j g(t)) for every j. Certify soundness and require the accepted count to equal the binary Burnside necklace count minus two. At every branching prefix compare the greatest accepted rank in the left child with the least in the right; these comparisons cover every consecutive pair. Check the two constant-endpoint steps separately for the displayed claim.",
    "progress_signal": "Produce a replayable DAG and verifier, not just a hash. For each non-suffix XOR at 38, report the predecessor's least period and root weight. At 43, every such XOR is a displayed counterexample; only minimum rotational distance greater than one is a graph counterexample."
  },
  {
    "idea": "Recover the actual neighbors of the 232 unresolved n=53 cuts, then reuse the extremum query on planted cuts.",
    "why": "The flank scans ruled out guessed endpoint locations, not the pairs crossing the cuts. Optimizing on either side costs no linear scan across a large empty gap and avoids guessing sparse flank offsets.",
    "compute": "For each cut C find the greatest nonconstant first rank a<C and the least b≥C, using all-rotation constraints. Deduplicate recovered pairs. For new cuts, take length-17 or length-19 displayed one-bit pairs X,Y with nonunit rank gaps; canonicalize X³s and XYXs for s in {01,10} and split their ranks at the highest differing bit. These planted cuts have an occupied child on each side. At n=38, if a full run is unavailable, use cuts seeded by PX,PY with P an endpoint or its one-bit flip.",
    "progress_signal": "Retain checked emptiness certificates for (a,C) and [C,b). Test a XOR b directly; when C is the endpoints' dyadic split this is equivalently the reflection test a+b=2C−1. A wide gap alone is not a failure."
  },
  {
    "idea": "Target the nonexempt side of periodic anchors: incoming steps to odd-root powers and outgoing steps from even-root powers.",
    "why": "The exception belongs to the predecessor. An odd-root square is an explicit right endpoint, not an excuse for its incoming step; an even-root power is a nonexempt left endpoint. This is a lower-cost alternative to a complete composite-length search.",
    "compute": "At n=38 use all 13,797 primitive odd-weight length-19 first words U as right anchors UU, of rank (rk(U)+1)(2^19−1). For left anchors use U^k with primitive even-weight first roots at (|U|,k)=(19,2),(13,3),(17,3),(19,3). For anchor rank b enumerate its displayed one-flip ranks b XOR (2^i−1), retaining canonical ones on the search side. Use the nearest retained rank as a bound and query for a closer canonical rank; if there is no bound, query to the list endpoint.",
    "progress_signal": "A closer canonical rank proves the displayed neighbor cannot be the immediate list neighbor. Extract the actual extremum and certify its open gap. For incoming hits, check the actual predecessor's primitive root before counting a counterexample."
  },
  {
    "idea": "Prepend zero to the nonconstant endpoints of the reported n=52 exempt jumps and search the old gaps at width 53.",
    "why": "This transfers an observed displayed mismatch to a prime length without assuming it remains consecutive. Prepending zero extends a longest initial cyclic zero run to a uniquely longest run, preserving endpoint minimality, rank, and displayed distance.",
    "compute": "Regenerate the n=52 tail by the half-word lift and select its displayed failures with two nonconstant endpoints. For each old gap (a,b), enumerate width-53 first ranks inside it, using certified rank-prefix pruning for wide intervals. A candidate ending in zero is not first; otherwise compare its leading zero run with the longest internal one. A strictly longer leading run suffices, a shorter one rejects, and a tie requires rotation comparison.",
    "progress_signal": "First recover the control split of (30,34) at width 9, whose sole new interior minimum is 33. At width 53, only consecutive pairs in the recovered subdivision count; the inherited endpoint mismatch alone proves nothing."
  },
  {
    "idea": "Use exact ordinal-parity tests between constructed anchors, including exception-free intervals at n=49.",
    "why": "The passed ten-bit parity cuts do not settle parity between nongrid anchors. An ordinal separation whose parity disagrees with the endpoint weight difference forces an equal-parity consecutive pair, which no rotation can repair.",
    "compute": "At p=53,59 take length-17,19 displayed one-bit nonunit-gap pairs U,V and canonicalize U³s and UV²s for two-bit suffixes s. Their weights differ by two. Compute their ordinal separation by differencing cyclic threshold-avoidance counts, removing constants before division by p. At n=49 instead end each interval at the first exempt rank at or above its cut, or at 1^49. There are nine nonconstant exempt seventh powers. For 14-bit cuts and even-root seventh-power anchors, compute unsigned and parity-signed interval counts by Burnside with fixed-word coefficients 1,6,42 for lengths 49,7,1.",
    "progress_signal": "Flag an odd prime-length separation, or an n=49 interval with even-minus-odd count unequal to −(N mod 2), since its right endpoint has odd weight and no internal step is exempt. Bisect by ordinal counts to recover equal-parity consecutive endpoints and certify zero intervening minima."
  },
  {
    "idea": "Strengthen the n=59 slab counts in stages: weight crossings first, then weight/run incidence flow and two-one distance profiles.",
    "why": "These are tests for graph failure even when weight parity alternates. The proposed cyclic 11-pair and run profiles are duplicates: #11 = weight − #01. Using actual endpoint types avoids trying every endpoint assignment.",
    "compute": "Start with occupied ten-bit rank bins. Difference exact cyclic threshold traces, remove constants, and divide by 59; recover endpoint ranks by count bisection. For weight counts N_k and endpoint weights u,v compute crossings F_k=2N_k−[u=k]−[v=k]−F_(k−1), starting at zero. Then count types (w,r) with r=#01 and test bipartite flow with demand 2N_type minus endpoint multiplicity, allowing only |Δw|=1 and |Δr|≤1. For an additional height test use s=1,2,4: height is w−2 if two ones occur s apart and w otherwise. Count both cases by traces with and without that pair forbidden; every graph edge changes height by exactly one.",
    "progress_signal": "A negative required crossing, a zero crossing separating occupied heights, or an infeasible flow flags an interval. Split it and test the join: if the join is adjacent, feasible child certificates would combine, so a child must still fail. Descend to explicit consecutive ranks and report their minimum rotational distance. Passing the tests does not establish adjacency."
  },
  {
    "idea": "Check the n=82 lifted tail with a maximum-rotation-rank DAG at half-length 41.",
    "why": "This covers a much larger composite length, but requires a fresh large DAG: the reported minimum-rank DAG at 41 does not certify maximum ranks. Nonconstant 41-bit half-words have primitive lifts, so almost the entire tail is nonexempt.",
    "compute": "Accept half-ranks s exactly when s is the maximum rotation rank of g(s), requiring 53,634,713,552 accepted ranks including constants. Under the lift w_i ↦ (1−w_i)1 the rank digits are (1−p_i,p_i) for half-word prefix parities p_i. Thus decreasing accepted half-rank gives increasing tail rank and preserves displayed distance. Compare neighboring extrema at each DAG split, skipping only the outgoing step from the lift of 1^41.",
    "progress_signal": "A non-suffix half-rank XOR on a nonexempt step yields explicit lifted words; a checked empty interval of maximum half-ranks certifies their consecutiveness in the tail. This tests the displayed claim at 82, not the prime-length graph claim."
  }
]
