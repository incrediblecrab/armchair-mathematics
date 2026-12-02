[
  {
    "idea": "At n=13, complete planted seeds from the two crossing ear stars at (0,2) and (1,3).",
    "why": "This gives an exact, reusable test with no branching over the two stars. Start here: the reported n=10–12 maxima favor the conjecture, and no proposal yet supplies a counterexample.",
    "compute": "Start with seed Y consisting of triangulations outside both stars containing at least three chords of {(2,4),(3,5),(5,8),(8,10),(10,12)}. Then vary the five-chord panel or select subsets of its majority traces. The same solver handles a common chord filtered by ear masks, ear count, or a chord threshold; compatible forced fans; and intersecting seeds from apex layers 4,5,11,12 at edge (1,2). In each star retain members outside Y meeting every member of Y on an interior chord, giving L,R. One-step rotation pairs the original stars by disjoint pairs: if at least |Y| pairs have neither endpoint retained, skip the seed. Otherwise find a minimum vertex cover K of the bipartite chord-disjointness graph on L,R.",
    "progress_signal": "Output the seed specification and K if |Y|+|L|+|R|−|K| ≥ 16,797. Checking seed intersection, edge coverage, and the count certifies the family without having to trust that K was minimum."
  },
  {
    "idea": "Search exact ear masks augmented by mutually crossing witness chords, starting with two witnesses at n=13.",
    "why": "This includes the still-open ear-only search at 13 while allowing disjoint ear masks to coexist. The crossing witnesses make optimal completion cheaper than a general triangulation search.",
    "compute": "For j=3,4,5,6 tally the 58,786 triangulations by exact ear mask and by whether they contain h=(0,j), k=(1,j+1), or neither. Branch on every pairwise-overlapping mask selection in the neither layer, not just maximal ones. Keep h- and k-classes meeting every chosen mask; subtract a minimum-weight bipartite vertex cover of the disjoint-mask conflicts between those layers. For a wider palette at n=13 or 14, use d_i=(i,i+floor(n/2)), 0≤i<floor(n/2). On a proposed ear-mask support, take all fillings of isolated masks. Each nontrivial component of the disjoint-mask graph must use one common d_i; choose the maximum-weight label present at every mask of the component.",
    "progress_signal": "List selected classes and exact multiplicities totaling at least 16,797 at n=13 or 58,787 at n=14. A smaller optimum excludes only the specified witness palette."
  },
  {
    "idea": "Use split-vertex pivot intervals for a lossless decision at n=13.",
    "why": "This is the most informative higher-cost search: it retains intersections on new chords, and an auditable negative result would settle the entire n=13 case rather than one construction.",
    "compute": "Split vertex 0 of each 12-gon base U into consecutive L,R. A pivot x in the ordered neighbor list D_U joins R to neighbors at most x and L to neighbors at least x, omitting boundary edges. For bases U,V with no common retained chord, set H=D_U∩D_V, a=min(H∖{1}), b=max(H∖{11}). Lifts x,y meet exactly when min(x,y)≥a or max(x,y)≤b. For fixed y the allowed x form an interval or are empty, and conversely. Thus selected pivots can be filled to an interval in each base without losing intersection. Search one possibly empty interval per base, testing endpoint pairs both within and between intervals.",
    "progress_signal": "A list of intervals containing at least 16,797 pivots in total reconstructs a counterexample. An independently checkable infeasibility certificate at that threshold proves the maximum is 16,796."
  },
  {
    "idea": "Exchange whole packets of partial triangulations against an ear star, using exact star loss rather than testing all pairs of completions.",
    "why": "Packet counts are inexpensive to verify, even when packets overlap. A star member missing every chord of a packet has a disjoint completion of that packet: in each face, extend its internal chords to a triangulation and rotate that triangulation by one face vertex.",
    "compute": "Use pairwise chord-overlapping packets G. At n=14 start with the +2 rotation orbit of {(13,1),(1,3),(3,5),(1,5),(7,11)}; at n=15 test compatible unions of +5 orbits of two- to four-chord packets of lengths 2 or 3. For an unbounded variant use four pairwise-overlapping packets of two or three decagon chords, with no common chord, and insert k≥3 vertices on (9,0). For S the (0,2)-star, count x=|{T outside S containing some packet}| and y=|{s in S disjoint from some packet}|. In the decagon variant, inclusion-exclusion and Catalan face products give x−y exactly; only one face grows, so dividing by C_k and clearing positive denominators gives a polynomial whose sign can be tested on integer k≥3.",
    "progress_signal": "Report G, the polygon size or inflation parameter, and exact integers x>y. The packet outsiders together with the surviving star have size C_(n−3)+x−y."
  },
  {
    "idea": "Optimize whole outsider bundles using full-chord conflicts and individual star completion.",
    "why": "This tests whether unrecorded chords rescue otherwise incompatible mask classes. It costs more per bundle than a witness-only test but computes the actual neighborhood, not an upper estimate of star loss.",
    "compute": "First take Q to be the (0,d)-star at n=13, d=3,4,5,6, and bundle outsiders by exact ear mask. Alternatively use an ear star and bundle outsiders of the (2,3)-gap-inflated octagon by their trace on all old-vertex chords and the two first-to-first and last-to-last inter-gap bridges. At n=14 use +2 rotation orbits with the ear star removed. Discard internally conflicting bundles; join two bundles if any cross-pair is chord-disjoint. For each bundle B precompute N_Q(B), the star members disjoint from at least one member. For an independent bundle selection J the exact completed size is |Q|+Σ|B|−|⋃N_Q(B)|.",
    "progress_signal": "Output the selected bundle identifiers and the distinct-neighbor count if the completed size exceeds C_(n−3). For d=3 at n=13, |Q|=9,724: the required net gain over Q is 7,073, not merely one."
  },
  {
    "idea": "Search endpoint-aware inflation palettes with an exact sign test over the entire growing-gap tail.",
    "why": "This covers large polygons without guessing a cutoff and avoids repeating the excluded retained-chord-only inflation model. The expensive step is selecting intersecting traces, so start with the smaller palettes.",
    "compute": "Start with the nine original ears of a nonagon plus the four chords from {0,1} to {4,5}; insert p=1,…,6 and q≥1 vertices on the respective gaps, with p+q≥4. Next try the ten decagon ears plus (0,5),(2,7), stretching (2,3),(7,8) with p=1,…,4 and n≥13. Larger variants use octagon marked-endpoint chords, block-tip ears, or inter-gap bridges. For each prescribed chord set B, its containment count is zero if crossing and otherwise the product of C_(face size−2) over faces. Möbius-invert to obtain exact trace weights. For a fixed pairwise-overlapping selection of nonempty traces, subtract C_(n−3) from its total weight. With p fixed and all further insertions on one unmarked arc, each nonzero face product has just one growing Catalan factor; clear positive denominators and test the resulting polynomial on integer gap lengths.",
    "progress_signal": "Report a specific pair of gap lengths or block size, the selected traces, and their exact integer total exceeding C_(n−3). A favorable asymptotic estimate or a tie is not a certificate."
  }
]
