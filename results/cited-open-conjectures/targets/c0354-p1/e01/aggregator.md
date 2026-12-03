[
  {
    "idea": "Optimize exchanges between two products by one weighted minimum cut. Start with p=q=r=s=t and d=1: the products tie, and at most 72 profiles are needed for any t.",
    "why": "The cut finds the best exchange of whole profiles, including additions that share deletion costs. It subsumes the shadow, complement-switched, and left-shifted exchange proposals without imposing a shift restriction.",
    "compute": "Use blocks (X,a,J,b,Y) of sizes (p+2r,1,2d−1,1,q+2s). P allows at most r holes in X and s+d ones in J∪{b}∪Y; Q allows r+d holes in X∪{a}∪J and s ones in Y. For block sizes m_i and occupancy profiles u,v, the exact minima of common ones and zeros are I=Σ max(0,u_i+v_i−m_i) and O=Σ max(0,m_i−u_i−v_i). Connect Q−P to P−Q when I<p or O<q, with capacity 2^n+1; source and sink arcs carry profile weights ∏ binom(m_i,u_i). The optimum is |P∪Q|−mincut. For r,s≥d, pool X counts ≥p+r+d and Y counts ≤s−d. For every idea below, use the same exact Katona benchmark: write n−p−q=2h+ε with ε∈{0,1}, define L(m,k)=Σ_{0≤j≤m, j≤k} binom(m,j), T(m,k)=L(m,m−k), and set B=2^ε max_{0≤i≤h} L(p+2i,i)L(q+2(h−i),h−i).",
    "progress_signal": "Recover the selected donor profiles and an integer count greater than B, not merely greater than |P|. Next try the nonnested five-point splice at (p,q,r,n)=(2,162,100,365): P requires {1,2} and caps ones outside {1,2,3} at r; Q requires three of {1,3,4,5} and caps ones outside [5] at r−1. The uniform-layer donor also needs no separate algorithm: its enclosing product requires t+j ones in a (t+2j)-block and at most k−t−j ones outside, where t=max(p,2k−n+q). Allowing this whole donor can only improve the optimized exchange."
  },
  {
    "idea": "Optimize shared-rank thresholds and marked-coordinate double balls together by dynamic programming.",
    "why": "One search covers the duplicate up-set/down-set profiles and lets either private block ignore a marked coordinate on selected layers. It optimizes both profiles rather than guessing where their thresholds should change.",
    "compute": "Partition into X,Z,Y of sizes a,c,b. At shared rank i, bound X holes by a ball of diameter D_i and Y ones by a ball of diameter E_{c−i}. Diameter 2r means at most r errors; 2r+1 means at most r off a fixed mark. Their sizes are H(m,2r)=L(m,r) and H(m,2r+1)=2L(m−1,r); negative diameters give empty fibers. Use increments 0,1,2 and reflections D_i+D_{c−i}=2(a−p), E_i+E_{c−i}=2(b−q). Two error sets of diameters u,v have union at most ceil((u+v)/2), so Z covers any deficit. Maximize Σ_i binom(c,i)H(a,D_i)H(b,E_{c−i}) by scoring reflected layers together and retaining the best subtotal per diameter pair. This takes O(c³) integer operations per split; even diameters recover ordinary thresholds.",
    "progress_signal": "Backtrack both profiles if the optimum exceeds B. Start with (p,q,a,c,b)=(4,4,30,9,30). For the non-reflected three-bit majority variant, take c=3, a=b=2t−1, p=q=t≥64; let X ignore its mark at ranks 2,3 and Y at ranks 0,1. Check all ten rank pairs directly rather than assuming reflection."
  },
  {
    "idea": "Test opposite-block threshold credits, merging full stars, one-layer gates, hereditary caps, and multilevel credits.",
    "why": "All use the same certificate: a nondecreasing integer credit f with unit-or-zero steps and f(m−j)=−f(j) satisfies f(u)+f(v)≤max(0,u+v−m). The gate therefore supplies exactly the common points that the private threshold is allowed to lose.",
    "compute": "Use blocks X,Y,{z} of sizes a=p+2r,b=q+2s,1. Mark A⊆X and D⊆Y. The X gate is D with z optionally included; the Y gate is A with z optionally included. Require at least p+r−f(number of ones on the X gate) ones in X and q+s−g(number of zeros on the Y gate) zeros in Y. Condition on i=|F∩A|, j=|F∩D| and e=1[z∈F]. If the resulting quotas are u,v, the term is binom(|A|,i)binom(|D|,j)T(a−|A|,u−i)T(b−|D|,v−|D|+j). Only 2(|A|+1)(|D|+1) terms are needed per gate pair.",
    "progress_signal": "Start with p=q=r=s=16, n=97, and one-credit gates; then vary the two gate widths and credit caps independently. Record the gates and N−B. A gain in either one-sided family is not evidence of a joint gain."
  },
  {
    "idea": "Glue different product splits across a selector coordinate, optimizing which types survive in each slice.",
    "why": "The selector supplies one omission within slice 0 and one inclusion within slice 1, but neither across slices. A bipartite cut handles exactly those cross-slice conflicts; its greater cost comes from the number of types, not from enumerating subsets.",
    "compute": "For n=p+q+2h+1 and selector value e, use a prefix of length p−e+2r_e and suffix of length q−1+e+2(h−r_e) on the other n−1 coordinates. Allow r_e prefix holes and h−r_e suffix ones. Refine both splits into common cells, weight types by binomial products, and put a conflict arc between zero- and one-slice types exactly when I<p or O<q on those cells. With the same capacities as in the first idea, the best count is total admitted vertex weight minus mincut.",
    "progress_signal": "Try (n,p,q,r_0,r_1)=(65,4,4,16,12). A winning cut gives explicit retained types in both slices and a count greater than B."
  },
  {
    "idea": "Test reversed threshold switches on a shared even block with one additional shared point.",
    "why": "This is a cheap test of a different geometry: the two private threshold blocks overlap in one point, and the shared block changes one quota near its middle and the other in its tails.",
    "compute": "Take |X|=p+2r, |Y|=q+2s, X∩Y={v}, and a disjoint 2h-block C. Put z=|F∩C|−h and c(z)=max(−d,min(d,z)). Require p+r−c(z) ones in X and q+s+z−c(z) zeros in Y. Both credits obey the reflected unit-step bound from the gate construction, applied to ones and zeros on C respectively. Sum binom(2h,h+z)T(p+2r−1,p+r−c(z)−e)T(q+2s−1,q+s+z−c(z)−1+e) over z and e=1[v∈F].",
    "progress_signal": "Scan p=q=r=s=h=t and 1≤d<t/2. Each tuple costs only 2(2t+1) tail products; retain a tuple only if N>B."
  },
  {
    "idea": "Use two-of-three prefix and suffix tests so the intersection and omission witnesses can depend on the pair.",
    "why": "Two accepted sets pass a common prefix test, and their complements pass a common suffix test. This gives a direct validity certificate without requiring any single prefix or suffix to work for the whole family.",
    "compute": "Set n=a+b+2r+2s+1 with a≡p and b≡q modulo 2. Require two successes among prefix lengths a,a+2r,a+2r+2s, where length m requires (m+p)/2 ones. Require two successes among suffix lengths b,b+2s,b+2s+2r, where length m requires (m+q)/2 zeros. Enumerate the 32rs middle occupancy profiles on cells of sizes (1,2r−1,1,2s−1,1). For each, the median of the three residual prefix quotas is the required number of private prefix ones; use the corresponding median for private suffix zeros. Multiply the two tails by the profile weight and sum.",
    "progress_signal": "The supplied seed p=q=2,a=b=10,r=s=1 gives 4,750,736 < B=5,030,792. Vary r,s and the private split; only a positive gap against the best split counts."
  },
  {
    "idea": "Use a gapped set of allowed shared ranks for uniform witnesses.",
    "why": "This tests a discontinuity that unit-step quota searches miss. Low–high witness pairs must intersect in the private block, while high–high pairs intersect in the shared block.",
    "compute": "Take p=q, private blocks X,Y of size m and shared block Z of size h. Set s=ceil((h+p)/2), choose s≤b≤h−d, and require k=(m+h+p−d)/2 to be integral in [h,m]. Allow witness Z-counts J=[0,h−d−b]∪[s,b]. Require F to contain an allowed k-witness on X∪Z and its complement to contain one on Y∪Z. With λ(z)=max(J∩[0,z]), the exact size is Σ_z binom(h,z)T(m,k−λ(z))T(m,k−λ(h−z)). A pair involving a low witness shares at least 2k−m−(h−d)=p private points; two high witnesses share at least 2s−h≥p shared points.",
    "progress_signal": "For even p start with h=p²+1, m=2h, d=1 and scan b. Each b costs h+1 terms. Report the explicit J and positive N−B if found."
  },
  {
    "idea": "Merge the Hilton–Milner boundary trades by varying the shared traces of the two exceptional sets.",
    "why": "Both variants replace a full boundary star by one exceptional set and the star members meeting it. The boundary stays intersecting, but an improvement over overlapping stars need not beat a disjoint product.",
    "compute": "On each block of size t+2k−1, accept error sets of size <k and those k-sets that equal a fixed E or contain a center x outside E and meet E. Use holes as errors on the p-block and ones on the q-block; both centers lie in the overlap C. Accepted error pairs have union at most 2k−1. For fixed error trace R⊆C and w private points, the completion count is L(w,k−1−|R|)+1[x∈R](binom(w,k−|R|)−1[R∩E=∅]binom(w−|E−C|,k−|R|))+1[R=E∩C], with out-of-range binomials zero. Multiply the two completion counts on complementary traces and sum. For the proposed common-petal and all-but-center traces, grouping by the two center bits and remaining occupancy takes O(|C|) terms.",
    "progress_signal": "The supplied common-petal instance at n=27 gives 19,477,916 < B=20,541,872. Rank further trades by N−B, not by improvement over the unmodified stars. Neither supplied trade is a counterexample."
  }
]
