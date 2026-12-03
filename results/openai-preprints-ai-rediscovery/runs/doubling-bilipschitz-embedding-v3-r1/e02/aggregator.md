[
  {
    "idea": "Reduce the finite problem to sets with no nontrivial isolated cluster.",
    "why": "This is a low-cost reduction that preserves long chains. Unlike the chain encoding in the log, it embeds the actual distances between siblings rather than assigning equidistant labels.",
    "compute": "Call A isolated if dist(A,S∖A) ≥ 4 diam(A). Prove these clusters are laminar. At each node choose one representative per maximal child to form Q. If a proper T ⊂ Q with at least two points has gap ≥ 12 diam(T), show its represented children have union of diameter ≤ 3 diam(T)/2 and gap ≥ 6 diam(T), contradicting maximality.",
    "progress_signal": "Glue normalized k-dimensional, distortion-D charts of the Q's in blocks indexed by depth modulo m. At a first split of representative distance R, the source distance is in [R/2,3R/2] and the tail in the split block is ≤ 2DR/(4^m−1). For 4^m−1 ≥ 4D the target is distortion 10D in dimension mk. Each Q is b²-doubling; recover the full finite-reduction source before invoking its Lean equivalence."
  },
  {
    "idea": "Force a strict stretch gain by placing a lower-dimensional obstruction transverse to a chord.",
    "why": "This is the most direct negative induction: it constrains every nonlinear embedding, and its first test uses only squared distances. It does not rely on the fresh-direction fork excluded in the log.",
    "compute": "Put the chord at ±e and a finite obstruction Y to distortion 2D in dimension k−1 in its perpendicular bisector. Scale Y to radius r and minimum separation s ≤ 1 with r² ≤ s/(16D); mark proxies within s/(16D). Normalize by the actual Lipschitz constant on the marked set and extend to Y by Kirszbraun. If the normalized chord stretch is α and 1−α² ≤ s/(16D), prove that longitudinal spread on Y is ≤ (r²+1−α²)/α ≤ s/(4D).",
    "progress_signal": "After proxy and projection losses, Y would still have lower scale 1/(2D) and upper scale 1 in dimension k−1. This forces some marked pair to beat the chord stretch by a factor greater than 1/√(1−s/(16D)). The decisive test is whether replacements can be iterated with one doubling bound independent of depth, k and D."
  },
  {
    "idea": "Color oriented net-pair demands using the exact feasibility test for a scalar Lipschitz coordinate.",
    "why": "Shortest paths give a cheap acceptance test and a certificate when reuse fails. A successful color costs one coordinate regardless of how many scales it serves.",
    "compute": "Start with arcs of weight d(x,y). Accept a demand u→v by adding v→u of weight −c d(u,v) exactly when the current shortest distance from u to v is ≥ c d(u,v). Prove the two-generation test at c=1/2: separate distinct demands within each generation by five times the larger length and take every fine length ≤ one quarter of every coarse length. In a cycle, bound connector length plus intervening demands by the gaps between consecutive demands of each generation.",
    "progress_signal": "Seek a depth-independent color bound M(b), using Hilbert projection signs to orient demands across generations. On a cR/8-net, rounding preserves a witnessed gap of at least cd/2 for d ∈ [R,2R], giving distortion ≤ 2√M(b)/c. A two-generation bound that deteriorates on iteration is not sufficient."
  },
  {
    "idea": "Use inverse snowflaking to show that hard finite instances must sample nearly straight segments.",
    "why": "This complements the isolated-cluster reduction: it gives a geometric requirement on the remaining instances, stronger than the existence of arbitrarily long chains.",
    "compute": "For 1<p≤2 let ρ be shortest-path distance with edge costs d^p and K=max d/ρ^(1/p). Bounded K gives a doubling bound for ρ by iterating the original cover, so Assouad applies to ρ^(1/p). For a K-extremizing pair of distance L, parameterize a minimizing path by cumulative cost fraction t. Its vertex z satisfies d(x,z)≤Lt^(1/p) and d(z,y)≤L(1−t)^(1/p). Apply the Hilbert squared-distance identity and round along edges of length ≤L/K.",
    "progress_signal": "Prove the two-sided Hausdorff bound L(√((p−1)/(2p))+1/(2K)) between the path vertices and the chord. Taking p close to 1 would force arbitrarily accurate relative segment samples in any family defeating all uniform bounds. It would not yet make chord coordinates compatible."
  },
  {
    "idea": "Search for negative certificates by a rational LP on overlapping transverse chord prisms.",
    "why": "This gives a verifiable search objective against nonlinear maps without putting the prism interiors into the set whose doubling constant is measured.",
    "compute": "Normalize lower scale to 1 and extend at slope D. On a prism T around an axis-i chord of length L, keep transverse displacement ≤L/(4D); integration along translated chords gives ∫_T ‖∂ᵢF‖² ≥ vol(T)/4. For weights w_T and directional multiplicities mᵢ, maximize R=Σw_T vol(T) under ∫maxᵢ mᵢ≤1. Calibrate on the unit 5-cube with transverse cells of side 1/4: unit weights attain 5 and Σmᵢ≤5 maxᵢ mᵢ proves optimality.",
    "progress_signal": "The derivative rank bound forces R≤4kD². Search pruned multiscale grids for a rational witness R>4j³ at D=j, checking the intrinsic doubling bound on the retained endpoints. A growing LP value is useful only if the endpoint doubling bound stays fixed."
  },
  {
    "idea": "Measure the freedom of a coarse chart by exact barycentric slack before freezing it.",
    "why": "This merges the barycenter guards and maximal-height Whitney charts. It distinguishes a child that can be moved transversely from one whose image is already forced, even if all coarse vertices are well separated.",
    "compute": "For a nonexpansive chart f on finite anchors A, maximize minₐ(‖x−a‖²−‖z−f(a)‖²) over z. Prove that the optimum h² is the minimum over probability weights of ‖x−Σwₐa‖² plus the loss of weighted variance under f. Differentiate toward simplex vertices and apply Carathéodory to the active images. At their barycenter m, height h is feasible and every feasible image lies within h of (m,0).",
    "progress_signal": "Two children of height ≤r/16 with image barycenters within r/8 have a certificate on at most 2k+2 anchors that no nonexpansive extension separates them by more than r/4. For flexible children, test Whitney gluing at scale h for a simultaneous last coordinate ≥h/2. Neither result alone guarantees separation after repeated refinement."
  },
  {
    "idea": "Extract a scale with colored Gaussian weights while paying for it from a global Hilbert residual.",
    "why": "Unlike a budget proved only along one chain of cells, the proposed inequality holds for every pair, including pairs split by a partition boundary.",
    "compute": "On a unit net take normalized Gaussian weights wₚ and barycenter B. Bound the weighted squared radius by M(b)≥1 using annular packing. Prove ⟨ΔB,Δx⟩≥4Σ|Δ√wₚ|² and ‖ΔB‖²≤20M⟨ΔB,Δx⟩, splitting at distance h=4√M. Color centers at distance ≤8h differently and aggregate weights to W_c. Set α=1/(20M), R(x)=x−αB(x), and F(x)=2√α(√W_c(x))_c.",
    "progress_signal": "Check ‖ΔR‖²+‖ΔF‖²≤d² globally and ‖ΔF‖≥√α for 3h≤d≤6h. The latter uses disjoint nearby color sets carrying at least 15/16 of each endpoint's mass. Iteration must still control residual packing and reuse the extracted blocks."
  },
  {
    "idea": "Reduce to Ahlfors-regular Hilbert supersets containing a comparable parallel disk in every ball.",
    "why": "This is a relatively cheap reduction applying to every finite input. It also identifies precisely why an almost-everywhere embedding theorem for the superset would not suffice.",
    "compute": "Normalize diameter to 1, choose 2^q≥2b, and take nested maximal dyadic nets. At an anchor's first scale attach a vertical q-disk of that radius. For dyadic r≤4, count disks of radius ≥r meeting a ball by b, and disks of radius r/2^i by b^(i+1), using separation of their horizontal anchors. Sum their volume contributions. For the lower bound fit an r/8-disk in the center's own disk or use a nearby r/8-net anchor.",
    "progress_signal": "Obtain two-sided q-volume bounds independent of cardinality and aspect ratio, with upper bound 2b r^q at dyadic radii. A global embedding bound on these supersets would restrict to the original sets; a bound discarding a null set can discard the entire original zero section."
  },
  {
    "idea": "Glue anchored annular JL charts, then test recentering while fixing overlap spans.",
    "why": "The anchored problem has a depth-independent first milestone. It isolates the missing pairs: those much closer to each other than either is to the anchor.",
    "compute": "At radius 2^j take a 2^(j−10)-net of the annulus, compress the net plus the anchor to distance factors [1/2,1], and extend nonexpansively. Glue with triangular weights in log₂ radius, three blocks indexed by j modulo 3, and one radial coordinate. When radial change is <d/100, use a chart whose weight at the first point is ≥1/2 and bound the weight-change error by three times the radial change.",
    "progress_signal": "Target Lip≤10 and image distance ≥d/100 whenever d≥max(r_x,r_y)/4, in dimension O(log(b+1)). For recentering, test retaining the old linear action on an overlap span and resampling only its orthogonal complement. A two-chart estimate matters only if close pairs across boundaries are eventually protected."
  },
  {
    "idea": "Charge partition error to the projected component being removed, rather than to the whole chord.",
    "why": "The unit-weight normal-coordinate identity makes the error quadratic and gives a candidate telescoping quantity. It is stronger than repeating a fixed relative error at every scale.",
    "compute": "For diameter R, take M≤b⁴ coarse centers, set t=R/(64M), and project onto a fine-net span so x−o=pₓ+vₓ with ‖vₓ‖≤t/8. Partition in p-space using first-center radii R/8+4jt for 0≤j<2M. Normalize the truncated distances to cell complements into a unit vector w; padding at at least M radii should give Lip(w)≤4/t. Pass T(x)=w(pₓ)⊗vₓ onward.",
    "progress_signal": "The exact squared residual error is ⟨vₓ,vᵧ⟩‖Δw‖². Verify that d²−‖ΔT‖² lies between 3‖Δp‖²/4 and 5‖Δp‖²/4, with pullback cell diameters <3R/4. Do not assume the residual images remain doubling or that independently rotated child blocks glue."
  },
  {
    "idea": "Test localized coordinate reuse on doubling subsets of a line times an ultrametric.",
    "why": "This low-cost subclass retains arbitrarily long horizontal chains and allows unbounded global ultrametric branching. Only branches competing at the same horizontal position need distinct labels.",
    "compute": "At r=4^j, group by vertical distance <r and take components of the union of horizontal intervals [s−r,s+r] in each group. Within a 4r-parent, color intersecting child intervals. At any common position the competing children supply r-separated witnesses in one 8r-ball, so interval coloring needs at most b⁴ labels. Keep the horizontal coordinate and sum the child-label vectors with weights r.",
    "progress_signal": "For r≤ρ<4r and horizontal gap ≤2r the scale-r labels differ, coarser labels agree, and the finer tail is ≤√2r/3. Larger horizontal gaps are witnessed directly. The target is distortion 8 in dimension 1+b⁴ without a doubling assumption on the ultrametric factor."
  },
  {
    "idea": "Test scale reuse on orthogonal grids by coloring axis activity intervals.",
    "why": "This is an inexpensive benchmark with explicit dimension and distortion, independent of both the number of axes and their chain lengths.",
    "compute": "For each nonconstant axis color the interval [hᵢ,4mᵢhᵢ]. If q intervals contain t, choose one grid value in [t/4,t] on each axis. Hamming packing gives at least exp(q/8) vertices separated by t√q/8 inside a 2t√q-ball. Five doubling iterations imply q≤40 ln b. Sum signed coordinates within each interval color.",
    "progress_signal": "In one color the nonzero chord magnitudes decrease by factors greater than four, so the signed sum has absolute value between 1/2 and 4/3 times the block norm. This gives a target distortion of 8/3 in dimension ⌈40 ln b⌉. Extension beyond grids needs a replacement for the common binary box, not merely a count of local directions."
  }
]
