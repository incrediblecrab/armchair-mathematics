[
  {
    "idea": "Trade whole count profiles between two near-optimal products with different free coordinates. Merge the permuted-complement and two-product shadow proposals into this search.",
    "why": "If either starting product is optimal, any net gain is decisive. A minimum cut tests all simultaneous trades, including additions that are unprofitable individually but share deletions.",
    "compute": "Use this benchmark throughout: L_m(h)=Σ_{0≤i≤min(m,h)} C(m,i), with empty sums zero. Write n−p−q=2k+e, e∈{0,1}. The best product size is B=2^e max_{0≤j≤k} L_{p+2j}(j)L_{q+2(k−j)}(k−j). For two pools P,Q, refine their blocks to common cells of sizes m_i. Profile u weighs ∏ C(m_i,u_i). Join opposite difference profiles when I=Σ max(0,u_i+v_i−m_i)<p or O=Σ max(0,m_i−u_i−v_i)<q. These are attainable minima. With profile weights as terminal capacities and conflict capacity 2^n+1, the best splice has size |P∪Q|−mincut.",
    "progress_signal": "Start with p=q=8 and blocks X,Z,Y of sizes 32,3,32. For distinct a,b∈Z, P requires 21 ones on X∪(Z−{a}) and 20 omissions on Y; Q requires 20 ones on X and 21 omissions on Y∪(Z−{b}), all lower bounds. Counts of X-ones and Y-omissions can be capped at 21. A cut giving size >B supplies the retained profiles and an exact certificate. No supplied proposal reports such a win."
  },
  {
    "idea": "Optimize both threshold paths on one shared block. This merges the rank-step allocations, Boolean intervals, left-shifted paths, extreme-layer cutoffs, borrowed ball ranks, and clamped uniform-seed enlargement.",
    "why": "One small dynamic program tests many families at once. It lets the intersection and omission thresholds change at different ranks rather than assigning the shared block permanently to either factor.",
    "compute": "Use blocks X,Z,Y of sizes a,c,b. At Z-rank i admit |X−F|≤R_i and |F∩Y|≤T_{c−i}. Use nondecreasing, 1-Lipschitz radii with R_i+R_{c−i}=a−p and T_i+T_{c−i}=b−q; half-integer radii include the rounded cutoff variants. The excess R_i+R_j−(a−p) is at most max(0,i+j−c), supplied by Z; complementary ranks certify omissions. Maximize Σ_i C(c,i)L_a(⌊R_i⌋)L_b(⌊T_{c−i}⌋). Pair reflected ranks and work outward from the middle, trying increments 0, 1/2, or 1 independently and retaining predecessors. This takes O((c+1)^3) integer score operations after tabulation.",
    "progress_signal": "Try p=q=t, c=2h+1, a=b=2t−h, 1≤h≤t/2. Backtrack both paths only if the maximum exceeds B. Skip repeating the integer-path case (p,q,a,c,b)=(2,2,12,3,12): its maximum 20,332,520 is below even the 12+15 product of size 20,541,872."
  },
  {
    "idea": "Splice two omission caps over a fixed intersection ball. The two cross-union cap proposals are the same construction in occupied versus omitted coordinates.",
    "why": "Only O(k²) profiles per side differ between the caps, independent of the private block sizes. This makes an exact cut inexpensive even for large n.",
    "compute": "Take |X|=p+2s, |Y|=q+2r, a spare bit z, and D⊆X of size d=2k−1. Require |X−F|≤s. Write i=|D−F|, j=|F∩Y|, e=1[z∉F]. The old cap is j≤r; the new cap is j≤r−k+i+e. Profile weight is C(d,i)C(|Y|,j)L_{|X|−d}(s−i). Join opposite difference profiles exactly when max(0,i+i′−d)+ee′+max(0,|Y|−j−j′)<q. Apply the weighted cut above.",
    "progress_signal": "Choose s,r making the old cap an optimal product, then look for added profiles heavier than their combined neighborhood. Skip p=q=2, |X|=|Y|=20, d=3: the supplied weight matching already rules out a gain there."
  },
  {
    "idea": "Perturb both factors using marked coordinates of the opposite factor and the spare bit. Merge the paired Hilton–Milner, clipped-credit, and extreme-rank closure variants.",
    "why": "At zero credit this is a product. These inexpensive sums test whether both factors can profit from the same spare bit after accounting for the cost each perturbation imposes on the other.",
    "compute": "Take |X|=p+2r, |Y|=q+2s, a spare bit z, and marks U⊆X, V⊆Y of sizes u,v. Require p+r−f(|F∩(V∪{z})|) ones in X and q+s−g(|(U∪{z})−F|) omissions in Y, both lower bounds. Use nondecreasing integer credits with steps 0 or 1 and f(i)=−f(v+1−i), g(i)=−g(u+1−i). These identities bound each pair's credit by its guaranteed witness overlap. Put T_m(h)=L_m(m−h). Sum C(u,i)C(v,j)T_{|X|−u}(p+r−f(j+e)−i)T_{|Y|−v}(q+s−g(u−i+1−e)−v+j) over marked occupancies i,j and z-bit e.",
    "progress_signal": "Start at an optimal split and test single-step tail credits, clipped linear credits, and credits with a flat middle. Each fixed pair costs O((u+1)(v+1)) terms. Record the two credit lists and N−B; gains for the isolated perturbations do not suffice."
  },
  {
    "idea": "Switch the role of an entire block between the two slices of a selector bit.",
    "why": "Unlike a one-sided cap exchange, this lets the shared block certify intersection in one slice and omissions in the other. Each slice is internally valid, so only cross-slice conflicts cost anything.",
    "compute": "Use blocks X,S,Y of sizes a,k,b and bit z. Write x,j for occupancies on X,S and y for omissions on Y. At z=0 require 2(x+j)≥a+k+p and 2y≥b+q−1. At z=1 require 2x≥a+p−1 and 2(y+k−j)≥b+k+q. Apply the profile cut to these disjoint pools using occupancies (x,j,b−y). Cap x at ⌈(a+k+p)/2⌉ and y at ⌈(b+k+q)/2⌉, summing merged weights: either saturated count already guarantees its respective bound against every opposite type. Only O((k+1)^3) types per side remain.",
    "progress_signal": "For (p,q,a,k,b)=(2,2,31,3,31), the exact target is mincut < 300540195×7423131482. Equality is not a win; a smaller cut identifies the two retained type lists."
  },
  {
    "idea": "Perturb a two-coordinate transfer with a Hilton–Milner witness.",
    "why": "This is a cheap even-surplus search. When p=q and b=a+1, transferring the two coordinates merely swaps product block sizes, so the perturbation starts at a tie rather than paying a transfer penalty.",
    "compute": "Take x=|X|=p+2a, y=|Y|=q+2b, and disjoint C,D⊆Y of sizes 2,d with 2≤d≤b. A trace is exceptional if it contains C and meets D, or contains D and meets C. Set h=2 for an exceptional trace, 0 for its complement, and 1 otherwise. Admit |X−F|≤a+h−1 and |F∩Y|≤b+h−1. Exceptional traces are 2-intersecting, which pays for both relaxed bounds. For i,j occupied points of C,D, compute h from i,j. The exact size is Σ_{i,j} C(2,i)C(d,j)L_x(a+h−1)L_{y−2−d}(b+h−1−i−j), only O(d) terms.",
    "progress_signal": "Sweep d at tied splits that attain B. A positive integer difference from B, not merely a gain over a nonoptimal transfer, certifies the tuple."
  },
  {
    "idea": "Use two shared blocks with independently positioned upper-shadow trades.",
    "why": "Two traces of the same total rank can receive different quotas. This tests a possibility the one-block path search cannot see, while still requiring only a double binomial sum per candidate.",
    "compute": "Use private sizes x,y of the same parities as p,q and shared sizes u,v. For private size m and target t choose d,h,k with 1≤d≤t/2, 0≤h≤u, 0≤k≤v. Put A=(m+t)/2 and J(i,j)=max(0,i+h−u)+max(0,j+k−v); require J(h,k)≥2d. Set H(i,j)=A−d when i≥h and j≥k, and A+max(0,d−J(i,j)) otherwise. J is the minimum overlap with a seed, so it pays the relaxed quota. Choose H_p,H_q independently. The size is Σ_{i,j} C(u,i)C(v,j)T_x(H_p(i,j))T_y(H_q(u−i,v−j)), requiring these many private ones and omissions respectively.",
    "progress_signal": "Start with even p=q=t, x=y=t², u=t, v=t+1. Try intersection seeds dense in the first block and omission seeds dense in the second. Save both seed triples if the sum exceeds B."
  },
  {
    "idea": "Exchange selected profiles of one uniform complete-intersection layer against an optimal product.",
    "why": "The layer alone fits inside a product; the meaningful test is whether some of its profiles collectively displace fewer product members than they add. Starting from an optimizer makes any positive net trade sufficient.",
    "compute": "For odd n−p−q choose a maximizing product P in the benchmark, with one free bit. Choose rank k, let t=max(p,2k−n+q), and take H={F: |F|=k, |F∩[t+2i]|≥t+i}, with i≥0, t+i≤k and t+2i≤n. Every pair in H intersects in at least t and hence has at least n−2k+t common omissions. Refine the product blocks by [t+2i] and run the profile cut between H−P and P−H. Place the intersection block first and the omission block last so the prefix splits at most one block.",
    "progress_signal": "The decisive inequality is mincut < |H−P|. The source-side additions then give an explicit positive trade. Prioritize smaller profile graphs before sweeping all ranks and prefixes."
  },
  {
    "idea": "Allow a fixed p-star below a selector threshold and all p-centers above it.",
    "why": "A globally fixed p-core cannot beat the benchmark. This selector removes the global core while preserving a cheap one-dimensional count, at the cost of keeping a fixed omission cap.",
    "compute": "Take |X|=p+s with 1≤s≤p, |Y|=m=q+2k, a p-set P⊆X and a d-set D⊆Y. Choose s<d≤m and (d+s)/2<a≤min(d,k). Always require |F∩Y|≤k. At j=|F∩D|<a require P⊆F and at most c(j)=min(s,max(0,j+a−d)) omissions on X; otherwise allow any X-trace with at least p ones. In a mixed pair D supplies the possible c(j)-point deficit. The size is Σ_j C(d,j)L_{m−d}(k−j)W(j), where W(j)=L_s(c(j)) below a and L_{p+s}(s) otherwise.",
    "progress_signal": "Sweep odd s first, using O(d) terms per tuple after tabulation. Only a sum greater than B certifies a counterexample; exhibiting multiple centers does not."
  },
  {
    "idea": "Plant a full Boolean interval in selected fibers and retain exactly its compatible product members.",
    "why": "This is a more restrictive trade, but it needs no cut: the two endpoints of the planted interval determine every required deletion.",
    "compute": "Take |U|=p+2a, |V|=q+2b and spare bit z. Start with K={F: |U−F|≤a, |F∩V|≤b}. Choose a p-set P⊆U and disjoint nonempty T,D⊆V with q<|D|<q+b. Put C=P∪T∪{z} and plant S=[C,[n]−D]. Retain K′={F∈K: |F∩C|≥p, |D−F|≥q}. Count K′ by binomial weights on P,T,D and the z-bit, using tails on unmarked coordinates. The exact union size is 2^(n−|C|−|D|)+|K′|−L_{2a}(a)L_{|V|−|T|−|D|}(b−|T|).",
    "progress_signal": "At a maximizing product split, compare the number planted outside K directly with |K−K′|. A strict surplus certifies the interval parameters; a tie only rules out that planting."
  }
]
