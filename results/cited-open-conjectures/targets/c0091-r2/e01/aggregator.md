[
  {
    "idea": "Search pentagon necklaces with alternating two- and three-edge seams first. This merges the split-pentagon and matching-word proposals.",
    "why": "Every pentagon imposes a constraint on any four-colouring: two vertices at distance two have the same colour, so their common neighbour needs its matching mate to supply a second colour. The planted five-colouring and the small transfer matrix make this the cheapest direct search for an obstruction.",
    "compute": "Label each pentagon modulo 5. A seam injects its domain by j ↦ j±1; the next domain is the complement of its image. Use the 240 proper labelled four-colour words on a pentagon as states. For each matched j↔k, require distinct endpoint colours and exactly two colours among the three neighbours at each endpoint. Multiply the seam matrices over the Boolean semiring. One concrete first period starts with domain {0,1} and has image lists (4,2), (4,0,2), (0,4), (2,3,4), each in increasing domain order.",
    "progress_signal": "For a specified period and repetition count, an all-zero diagonal certifies minimum five: the pentagon labels themselves give the upper witness. A nonzero diagonal instead recovers an unrestricted four-colouring. No zero diagonal is asserted here."
  },
  {
    "idea": "Saturate diamond-capped binary trees of edge 2-sums, merging the Petersen-only and mixed-block versions.",
    "why": "A diamond forces its two ports to have the same colour. This is a genuine boundary constraint, not merely a failure to merge planted colours. There are only seven equality patterns on two port colours and their respective exterior colours once both crossing edges are required to be proper.",
    "compute": "Use a Petersen root, Petersen/K3,3/K4 nonroot blocks, and a final diamond cap. For each subtree compute its feasible subsets of the seven patterns at palette sizes 4 and 16. At a node enumerate equality partitions of the block vertices, two exterior variables and two port variables per child; check every retained edge, every block neighbourhood and both child interfaces. Sixteen suffices because each local bag has at most 16 variables and child palettes can be renamed independently on matching interfaces. The final cap accepts exactly root patterns with equal exterior colours.",
    "progress_signal": "Cap acceptance at 16 but not 4 yields an explicit tree by backtracking, a colouring, and a rejecting four-colour table. If saturation finishes without separation, it excludes the whole family: there are at most 3^7 nested table pairs."
  },
  {
    "idea": "Search odd necklaces of octagon–square tiles through their two-edge seams.",
    "why": "Five colours suffice by alternating a pair on each octagon, using disjoint pairs on successive octagons and two colours outside the octagon pair on its square. Four cannot work with every octagon alternating: successive pairs would be complements around an odd ring. The unrestricted test has only 144 seam states.",
    "compute": "Use octagon left ports (0,p) and right ports (r,q), with r nonzero even and p,q distinct odd positions; match the other four positions bijectively to a square. Start with five tiles, then vary the word and odd length. Record the ordered endpoint colours of both seam edges. Accept a tile transition only if the two seam states extend to proper colours on both cycles with exactly two neighbour colours at all 12 vertices. Do not impose alternation.",
    "progress_signal": "An explicit odd word of length at least five with zero Boolean product diagonal certifies minimum five. A positive entry identifies a nonalternating colouring that defeats the proposed obstruction."
  },
  {
    "idea": "Combine the shuffled 10/15-position blocks and the 7/8-position panels into one two-rail permutation search.",
    "why": "Both constructions use the same five-colour witness and the same 144 boundary states. Short panels are cheap to tabulate; their matrices can also be reused in mixed words.",
    "compute": "On each panel match rail position j to position p(j) on the other rail, with p(j)−j congruent to ±1 modulo 5. Use admissible 7/8-position permutations and the proposed 10/15-position shuffles; require total length congruent to 5 modulo 10. For each panel tabulate pairs of incoming and outgoing seam states that extend across both rails and all matching edges, checking each panel vertex's full neighbourhood. Search products with predecessor links, retaining total length modulo 10.",
    "progress_signal": "A zero-diagonal product at residue 5 gives the explicit panel word and the lower certificate; rail index modulo 5 gives the colouring. Exhaustion of the finite product search excludes the chosen panel alphabet without a length cutoff."
  },
  {
    "idea": "Test periodic Hamiltonian matchings of chord spans 4 and 6.",
    "why": "The witness c(i)=i modulo 5 works for every admissible matching. Reciprocity makes the parameter space easy to enumerate, and the same bounded-window computation handles short examples and large repetitions.",
    "compute": "Choose a period d of length p with entries ±4,±6 and d[i+d[i]]=−d[i] modulo the period indices. Take N=pr divisible by 20. Start with d=(4,6,4,−6,−4,6,−4,−6), r=5. Shift a proper seven-colour-position window by one position, appending one of four labels. When the last position of {v−1,v,v+1,v+d[v]} arrives, check properness at v and exactly two neighbour colours. All positions fit in the old window plus the arrival. Power the one-period Boolean product to r.",
    "progress_signal": "Zero diagonal gives a certificate for that exact (d,r), not just for colourings of period p. A nonzero diagonal reconstructs a colouring of the full N-cycle."
  },
  {
    "idea": "Test Petersen dot-product chains with varying ordered edge cuts.",
    "why": "Four simultaneous crossing edges can constrain equality patterns in ways a two-edge splice cannot. Unlike the planted families, this search must establish that any homogeneous colouring exists before treating four-colour rejection as a hit.",
    "compute": "In the standard Petersen labelling, start by cutting u2u3 and v1v4. Append copies of P−{u0,v0} at ordered ports (u1,u4,v2,v3), cutting two ordered, oriented, vertex-disjoint internal edges in each nonfinal copy. Record the joint equality partition of all eight endpoints of a cut. Enumerate local partitions, checking edges and complete neighbourhoods, and propagate reachable cut states between cap vectors. Use palettes 4 and 16: each enlarged tile has at most 16 positions, and matching interface partitions glue by relabelling.",
    "progress_signal": "A word rejected at 4 and accepted at 16 gives a graph on 18+8|w| vertices. Save the rejecting reachable sets and backtrack the accepting colouring. Snarkness alone supplies neither certificate."
  },
  {
    "idea": "Search five-square columns with variable opposite-port pairings, rather than twisted three-square rings.",
    "why": "The three-square twist can be eliminated exactly. In port order (a−,a+,b−,b+), colour squares 0,1,2 respectively by (1,2,0,0), (3,0,1,1), (2,2,0,1). Every right b-port is 1 and every left b-port is 0. Straight and crossed seams therefore give identical neighbour colours, and direct inspection gives exactly two at every vertex.",
    "compute": "For the five-square strip, use rows j modulo 5 and ports h−,h+,d−,d+. Match h+ to the next row's h− in the same column; match d+ to the next row's d−, advancing one column only in rows 0 and 2. Vary the opposite-port pairing of each square, retaining a straight column. Tabulate the 144 states of the two crossing matching edges. At every port require its own colour to differ from both square neighbours and its mate, and the three neighbour colours to have cardinality two.",
    "progress_signal": "A zero-diagonal word of length at least three certifies minimum five: in row j, colour h+ and its opposite j, and the other diagonal j+2 modulo 5. The three-square assignment above needs no search and rules out every twist word in that separate family."
  },
  {
    "idea": "Screen GP(p,2) at prime lengths using one fixed transfer matrix.",
    "why": "One four-colour matrix handles every prime p≥7. Screen for rejection first; only rejected lengths need the more expensive unrestricted-existence test.",
    "compute": "Record (a,b;r,s,t,w)=(u[i−1],u[i];v[i−3],v[i−2],v[i−1],v[i]) as colours. Shift to (b,x;s,t,w,y) iff x≠b, y≠t, x≠y and both {a,x,w} and {r,y,a} have size two. Test the diagonal of T_4^p. On rejection repeat with 14 colours: the six initial labels can be kept fixed while injectively renaming the six live labels and two arrivals, which preserves cyclic closure.",
    "progress_signal": "A prime with zero diagonal at 4 and nonzero diagonal at 14 supplies both certificates. Zero diagonals at both sizes mean the graph does not satisfy the question's premise."
  },
  {
    "idea": "Merge the odd octagon rings with variable cyclic orders or permuted four-edge junctions.",
    "why": "Both have a five-colour witness from a closed odd walk on C5: at walk position j alternate j and j+2 on the octagon. Four colours fail under alternation, but testing all octagon words is costlier than testing the two-edge-seam tiles.",
    "compute": "Encode each octagon by its ordered left/right ports and each seam by its port bijection, covering both proposed constructions. Use all 6564 proper labelled four-colour words on C8 as states. For every joined pair check edge inequality and the full neighbourhood at both ends using their respective cyclic words. Multiply the resulting seam relations with actual colour labels through the closing seam.",
    "progress_signal": "A zero diagonal for a specified odd ring of length at least five excludes even colourings that split octagon parity classes. Failure of the alternating restriction alone does not."
  },
  {
    "idea": "Test the pentagon-column graphs GP(5m,2m), starting at m=5 and then m=15,25,… .",
    "why": "Each inner pentagon forces a repeated colour under four colours, and the outer rim couples five rows at a time. The five-colour witness is explicit, but the natural four-colour transfer is larger than the necklace transfers.",
    "compute": "Write i=j+mr with 0≤j<m. Modulo 5 give u_i colour x=r+2j and v_i colour x+2 except at j=0, where it gets x−2. For the lower test use states (A,B) of adjacent outer columns, unequal in each row. Allow (A,B)→(B,C) when some proper inner pentagon Y, in step-two row order, satisfies Y_r≠B_r and both {A_r,C_r,Y_r} and {Y_(r−2),Y_(r+2),B_r} have size two for every r.",
    "progress_signal": "Check the twisted diagonal, not the ordinary trace: minimum five is certified exactly when every (T^m)[s,ρs] is zero, where (ρA)_r=A_(r+1) on both columns of s."
  },
  {
    "idea": "Reserve Petersen replacements around an odd flower-snark ring for the costliest search.",
    "why": "It combines variable Petersen cuts with a twisted cyclic closure, but has three crossing strands and no planted upper witness. Both the four-colour obstruction and unrestricted feasibility must survive the twist.",
    "compute": "For each letter cut disjoint oriented Petersen edges xy and lr; add Cx and Dy, join r to the next l, and continue the C and D rails, swapping them only at closure. Record the three ordered crossing colour pairs. For each tile check all 12 vertices using the prescribed exterior colours. For a repeated word with product M, test (M^m)[s,swap_CD(s)] at palette sizes 4 and 18. Eighteen suffices: a tile with exterior positions, or three boundary states during relation composition, mentions at most 18 labels. Preserve joint equality patterns when compressing relations.",
    "progress_signal": "An explicit word and repetition count of odd total length at least five, with empty twisted diagonal at 4 and an accepting walk at 18, yield a counterexample after backtracking the colouring."
  }
]
