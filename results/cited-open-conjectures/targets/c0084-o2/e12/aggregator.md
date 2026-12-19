[
  {
    "idea": "Start with the 48 free-product gluings w=A s B, where A=bcabcab, B ranges over finite B₃, and s is a free involution.",
    "why": "This is the cheapest protected-positive test. The known positive u=bcab gives q_w(u s r)=1+q_B(r)>0 for every r≤B, so a failed search cannot be explained by loss of the intended positive.",
    "compute": "Write I_D=[e,D] and K=I_A I_B. Test x∈I_u I_r with x≠ur: then x≤u s r but x is not its reflection neighbor. Compute d_w(x)=d_K(x)+#{(p,t)∈I_A×I_B:pt=x}, where d_K counts reflection neighbors in K. The neighbors containing s are exactly p s t for those factorizations, and q_w(p s t)=q_A(p)+q_B(t). Check upward neighbors in K as well.",
    "progress_signal": "Count zero sources below a protected positive for which every factorization neighbor is zero; only the K-neighbors can then detect. Here and below use J=∅: a hit requires reduced x,z,w, evidence x≤z≤w, d_w(z)>ℓ(w), and degree ℓ(w) at x and every upward reflection neighbor, including jumps."
  },
  {
    "idea": "Finish the deep-source marker search before enlarging the parameter ranges; then test asymmetric trims using the same interval computation.",
    "why": "The 27 tops in (3,3,∞) were excluded only through corank seven. The 51 mixed double-coset maxima in (3,6,∞) were tested at every depth, but that does not exclude their proper trims. Both gaps admit finite tests with no conjectural filter.",
    "compute": "First test sources of corank ≥8 in the logged 27 tops. In (3,6,∞), take H=⟨a,b⟩, K=⟨b,c⟩ and test proper trims of the 51 maxima. Then use cores (ca)^i b(ca)^j, 1≤i,j≤8; (ca)^i b(ac)^j b(ca)^k, 1≤i,j,k≤4; and ((cb)^j ca)^n, 0≤j≤2, (2j+2)n≤16. Enumerating each distinct HuK covers both cap choices and trims, with at most 72 tops per core. Cache the graph of its maximum and restrict it to each untested principal interval. Generate downward edges by single deletions, retaining nonreduced products.",
    "progress_signal": "Propagate positives downward along covers, independently of reflection adjacency. Among zeros reached, record the minimum number of positive upward neighbors and retain a specific reachable positive. Zero detectors is decisive; no reached zeros means the trim did not create the configuration being sought."
  },
  {
    "idea": "Lift the entire length-29/30 marked cover from (4,6,2), opening the ac braid first to ∞.",
    "why": "This uses the strongest logged near miss. A lift of the distant vertex with defect at least two at the lower top is guaranteed to remain positive at the upper top. Unlike lifting the source alone, this separates loss of the last detector from loss of the last positive.",
    "compute": "For the logged v=abcbcbacbacbcbacbcbacbacbcbacb, evaluate all reduced spellings upstairs and deduplicate V. Find equal-length lifts W⋖V of the lower top obtained downstairs by deleting the second letter, and lifts X≤Z≤W of the logged x,z. For each old vertex h use q_V(h)=q_W(h)+n(h)−1, where n counts reflection neighbors newly in I_V. Require q_V(X)=0, not q_W(X)=0. Check every old and new upward neighbor of X. Prioritize q_W(Z)≥2; if the marked lift is not positive, test positive reachability above X independently.",
    "progress_signal": "Record separately whether the buffer survives, how many old detectors disappear, and how many new detectors appear. A buffered lift with one remaining detector would already improve on the logged minimum of two; only zero with the full certificate refutes lookup."
  },
  {
    "idea": "Remove the two near-miss detectors by projection, then rebuild the interval in the reflection subgroup.",
    "why": "This is a modest first test on a known 11,520-vertex interval. Killing b separates both known detectors from x because one inserts a and the other c. It does not preserve intrinsic degrees or guarantee a positive, so neither can be borrowed from the ambient calculation.",
    "compute": "In (4,6,2) take π onto ⟨a,c⟩ fixing a,c, H=ker π, and r=π(x)=c. Use intrinsic generators s_k=kbk⁻¹ for k∈{1,a,c,ac}; the orders against s_ka,s_kc,s_kac are 2,3,∞. Start with the logged upper top v, then v(acb)^j for 1≤j≤4. Extract {gr⁻¹:g≤v(acb)^j, π(g)=r}, take its intrinsic maxima, and rebuild each principal interval from reduced H-words. Test X=xr⁻¹ first, then all sources in those intervals.",
    "progress_signal": "The meaningful first result is an intrinsic zero below an intrinsic positive after both ambient detectors have been separated. Count its intrinsic detectors; a degree calculation in the extracted set rather than a principal H-interval is not a certificate."
  },
  {
    "idea": "Search common tops of two explicitly disconnected former detectors in the braid-split G₂ example.",
    "why": "The earlier split excluded particular lifted stars, not all common tops. Here both intended positives are already above the same source and neither can detect it directly. Only their defects, not their order or nonadjacency, need to be recovered by choosing a top.",
    "compute": "Use (m₀₁,m₀₂,m₁₂)=(6,3,6), x=10201, z₊=10210212 and z₋=21201201. Positions 1,2,3,5,7 give x≤z₊; inversion gives x≤z₋. Confirm nonadjacency by single-letter deletion at z₊ and z₋. Enumerate their common tops through length 18. At each zero source x, test the two marked vertices for positive defect first, then the rest of [x,w], and compute the complete upward star.",
    "progress_signal": "A common top with q_w(x)=0 and either marked defect positive shows that the braid split preserved a distant positive without restoring its edge. The number of other positive neighbors then measures exactly what still prevents a counterexample."
  },
  {
    "idea": "Protect the affine G₂ jump detector in a top parabolic coset and search one cover outside that coset.",
    "why": "Unlike braid splitting, this construction preserves the positive defect exactly. A lower cover outside the coset is four ranks below the protected positive, so that positive cannot itself detect the proposed source.",
    "compute": "Adjoin d with m(d,0)=3, m(d,1)=2, m(d,2)=∞ to H=⟨0,1,2⟩. For each minimal u∈H\\W of length 1–10 take w=vu, v=21201201201212. In Hu, parabolic projection keeps all upward neighbors in the coset, and exactly ℓ(u) downward neighbors leave it; hence q_w(hu)=q_v(h). Enumerate lower covers x of 01201u outside Hu. The protected z=01201212u has d_w(z)=ℓ(w)+1. Compute the full ambient star at each zero x.",
    "progress_signal": "Tabulate detector counts by tail length only for zero lower covers. Every such source already has a certified positive above it, so zero detectors suffices without a separate reachability search."
  },
  {
    "idea": "Couple two two-detector stars by opening just one cross commutation.",
    "why": "The uncoupled product supplies a marked non-neighbor of defect two, rather than merely diluting the detector count. The first stage costs at most 3,432 word shuffles before deduplication.",
    "compute": "Use finite B₃ with top bcabcab and affine C₂ with top BABCBAB, where m_AB=m_BC=4 and m_AC=2. Change only m(b,B) from 2 to ∞. Evaluate every shuffle of the two top words; projection to the product certifies length 14. For x=bcbA find length-eight z≥x projecting to (bcab,ABAB). Test d_w(z)>14 and the complete star at x. If d_w(z)≥16, also test each upper cover of w: z stays positive at length 15, but all source-neighbor degrees must be recomputed.",
    "progress_signal": "Distinguish shuffles preserving a positive at length eight from those preserving the full two-unit buffer. Only the latter justify a cover extension without first searching for another positive."
  },
  {
    "idea": "Pin the observed seven-vertex slice in (6,6,3), testing tops that realize it rather than only extensions of the original top.",
    "why": "The logged full degrees 20 and 17 show why a slice increase alone is insufficient. Pinning the slice while requiring its lower endpoint to have zero full defect targets that obstruction directly. There are only two proposed sources per surviving top.",
    "compute": "Use w₀=bacbacbacbcb, y=bcbcbc, z=abcbcbc and P=span(α_a,bα_c). Recover the slice's two intrinsic length-three maxima. Search tops of lengths 13–24 containing both and excluding every intrinsic length-four vertex of that coset. Require slice degrees 3,4 and d_w(y)=ℓ(w). For extensions w≥w₀ of length 12+k, prune using N(y)=k−8 and N(z)≥k−4, where N counts new neighbors relative to I_w₀. Verify d_w(z)>ℓ(w) directly, then test x=bcbcb and cbcbc.",
    "progress_signal": "The first useful survivor has the pinned slice, zero full defect at y, and positive full defect at z. For either lower cover x, the chain x⋖y⋖z certifies reachability while parity rules out z as a detector of x."
  },
  {
    "idea": "Plant a rising dihedral slice using the reflection labels of the smallest B₃ star, then test one cover below its zero endpoint.",
    "why": "This merges the detector-plane transplants into one test: prescribe the slice by inclusion and exclusion, but judge the source only in the full interval. Small finite slices are cheaper than enumerating large top extensions.",
    "compute": "Start in (3,4,4) with p=aba, r=aca and M=a⟨b,c⟩a. For coset minima g of length ≤6 and tops of length ≤18, require both alternating length-k elements times g below the top and neither length-(k+1) element, for k=2,3. Test y=g for k=2 and y=pg,rg for k=3. In (3,4,∞) use p=bab, r=c, g=bcb, y=(pr)^j g, k=2j+2 for 0≤j≤3; bound top length by the longer required maximum plus six. For each zero y with a directly verified positive slice neighbor, test all lower covers outside Mg. A bounded adjacent-slice variant uses finite B₃ plus d with m_bd=6 and d commuting with a,c: test x=bcb, y=xd in reduced insertions of at most six letters into bcabcabd.",
    "progress_signal": "Count realized two-maximum slices, then zero endpoints with an actual positive neighbor, then zero lower covers. These stages distinguish an unrealizable slice from a realized slice whose full ambient star still detects."
  },
  {
    "idea": "Use one exact bounded-word equality engine for two unbounded decisions: deeper fixed coranks in (3,3,∞), and all coranks for a single alternating middle in (3,6,∞).",
    "why": "This is the highest setup cost but can exclude infinite parameter families. Both groups are amalgams of finite dihedral groups over ⟨b⟩. Their context-free word problems give effective Presburger equality tests for bounded sequences of alternating runs: mark power slots separately, fix their order by a regular language, and take the Parikh image.",
    "compute": "For reduced w=(ac)^i b(ca)^j b(ac)^k, i,j,k≥1, start at source coranks 8,9, then 10–12. Encode a corank-h vertex by h deletions with reduced result. Test reducedness by the two-letter deletion condition, order by bounded subword deletion, and reflection edges by one possibly nonreduced deletion. Zero means exactly h distinct upward neighbors; positive means at least h+1. Separately, for w=L(ca)^nR with n≥1, L∈⟨a,b⟩, R∈⟨b,c⟩, select canonical reduced cap/run spellings before testing subwords. Each template then has one integer to count. Opposite parity and (uy⁻¹)²=e characterize reflection neighbors: every involution is conjugate into a finite factor, where odd involutions are reflections. Count the resulting one-dimensional Presburger fibers, not spellings.",
    "progress_signal": "Replay any satisfying parameter by ordinary interval enumeration and print its exact star. An emptiness decision excludes only the specified coranks in the three-run family, but all sources in the single-middle family. Neither conclusion follows from stabilization in finite samples."
  }
]
