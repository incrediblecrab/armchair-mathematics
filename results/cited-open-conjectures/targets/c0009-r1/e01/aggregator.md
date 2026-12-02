[
  {
    "idea": "Search the three-clique offset bands first: target (a,b)=(9,3) on consecutive red cliques A,B,C of sizes (7,6,7).",
    "why": "The cheapest pass has only 6,241 candidates. Make A_xB_y blue when y−x is in S, and B_yC_z blue when z−y is in T. Make A_xC_z red exactly when the endpoints have a common blue neighbor in B. This excludes every blue triangle without adding unnecessary red closing edges.",
    "compute": "Each interface has 12 possible offsets, hence 79 choices for one interval including the empty set, or 794 for a union of at most two intervals. For the exact red test, initialize low[i]=high[i]=1 and sweep spans d upwards. On each red edge i<j of span d, maximize low[i] with 1+high[j] and high[j] with 1+low[i], reading pre-d values. Deleting the first extreme leaves exactly an opposite-start path of smaller span, so this O(N²) test covers both reflections.",
    "progress_signal": "Explicit S,T with both maxima at most 8 certify R_ref≥21 against the predicted 20. If the one-interval pass fails, the two-interval pass still has only 794² candidates at these sizes. No passing parameters are supplied."
  },
  {
    "idea": "Test repeated ranked middle blocks, starting with the 12⁴ strict-step settings at (a,b,N)=(14,5,58).",
    "why": "Strict interior steps make the closing interface depend on b, unlike the duplicate weak-rank proposals. The weak-rank family is cheaper to study as a triangle seed: a successful seed already works for every b, so retrying it at larger b cannot evade a known exact triangle case.",
    "compute": "For the strict test use block sizes (11,12,12,12,11), middle ranks 0 through 11, and end ranks f_i=(p+ri) mod 12, g_j=(q+tj) mod 12. Consecutive blue comparisons are f_i≤k, k<l, and k≤g_j; the closing edge is red iff f_i+2≤g_j. Make blocks red and other interfaces blue. Compute the red maximum D on one merged end–middle–end triple with both boundary comparisons. Its two joins cannot occur in the same nested path; a middle–middle red edge spans at most 13 vertices, and 13 is attained. Thus the full maximum is max(D,13). For weak comparisons use identical sorted middle words of size s, with closing edges red iff f_i≤g_j; the middle–middle bound becomes s.",
    "progress_signal": "A strict tuple with D≤13 is a certificate. For the weak version start at s=8 with 12 end vertices in total: a three-block maximum of 8 certifies a counterexample at a=9 for every b≥3. Mirrored end words and few-run end permutations are restrictions of this same search."
  },
  {
    "idea": "Search arbitrary two-run interfaces at (7,4) on K_21 before trying larger Boolean, subset, or parity templates.",
    "why": "Layer sizes (6,5,5,5) give just 320 positive two-run weight assignments and 4,096 triples of Boolean transition matrices. This exhausts the small template without assuming that a rank comparison is the right interface.",
    "compute": "Color layers red. Let U,V,W specify blue edges on successive interfaces; color a first-to-last run pair red exactly where the Boolean product UVW is 1. Make the other interfaces blue. A blue monotone 4-cycle must use one vertex per layer, so its forward path forces its closing edge red. Test each coloring by the red span sweep. For larger templates use the same product rule with interval neighborhoods, subset inclusion, or level-and-bit transitions. A single bit flip at closure and alternating bits around an odd ring are the same parity obstruction after layerwise bit relabeling.",
    "progress_signal": "Weights and matrices with red maximum at most 6 certify R_ref≥22. Exhausting the 320·4,096 cases without a hit excludes only these layer sizes and two-run interfaces, not the larger templates."
  },
  {
    "idea": "Exhaust the reflection-symmetric 14-label blow-ups at (9,3) on K_20.",
    "why": "This triangle-free template has a small enough *complete* order search. Blue means circular distance at least 5 modulo 14; a blue triangle would require three clockwise gaps totaling at least 15. Host reversal adds 7 to every label, so one red orientation suffices.",
    "compute": "Choose ordered representatives x₁,…,x₇ of the antipodal pairs, followed by x₇+7,…,x₁+7. Give paired runs the same positive weight w_i with Σw_i=10. There are exactly 2⁷·7!·C(9,6)/28 = 1,935,360 settings up to dihedral relabeling. Reject weighted red cliques of size 9 before applying the span sweep.",
    "progress_signal": "A representative list and seven weights with direct red maximum at most 8 certify a counterexample. A completed negative enumeration rules out this entire symmetric template at N=20."
  },
  {
    "idea": "Search periodic blue span rules, ranking small variable-step periods ahead of free residue windows.",
    "why": "These colorings need not decompose into red clique layers. For F(x)=x+d[x mod p] nondecreasing with positive steps, coloring xy blue iff F(x)≤y<F^(b−1)(x) blocks closure automatically: every increasing blue path of b−1 edges ends at or beyond the upper cutoff.",
    "compute": "Start with small p and cyclic d[r+1]≥d[r]−1. For the more general jump matrices, use minimum allowed positive spans L_rs and upper cutoffs from the (b−1)st min-plus power of L. The red span sweep needs only low and high values per residue: a shorter continuation translates by a multiple of p inside the new edge. For free period-five windows at b=3, let D_rs be the allowed positive spans from residue r to s. Check that (D_rs+D_st)∩D_rt∩[1,N−1−r] is empty for all 125 triples, using representatives 0≤r<5.",
    "progress_signal": "Publish the steps, matrix, or windows at N=floor((a−1)(2b−1)/2), together with the exact red maximum below a. For free windows the empty triangle intersections are also required; a low red maximum alone is not evidence."
  },
  {
    "idea": "Search the remaining triangle-free label blow-ups in stages: eight-label Wagner first, then the 13-label circulant, then the weighted Grötzsch graph.",
    "why": "The Wagner and eight-vertex Andrásfai proposals are one graph: multiplication by 3 modulo 8 sends blue differences {±1,4} to {±3,4}. Two-pass orders are already included in arbitrary orders with at most two runs per label. The other label graphs are genuinely different, but have larger order searches.",
    "compute": "Start Wagner at N=20 with alternating label totals 2,3, or N=32 with totals 4. For the 13-label graph use blue differences {±1,±5}, doubling seven labels and leaving six single at N=20. Reserve the 22-run Grötzsch search for later; its proposed weight ray gives N=145t and a=58t+1. For large weights, test selected run counts summing to a. Each occupied run has a consecutive selected-rank interval I_i. For every blue run pair require I_i+I_j to miss {a−1,a} for the direct orientation, or {a−2,a−1} for the reflected one. These are exact integer feasibility tests.",
    "progress_signal": "Return a specific word and weights for which both orientation tests are infeasible at the threshold. Triangle-freeness survives every ordering; a red clique bound is only a pruning test, not the path certificate."
  }
]
