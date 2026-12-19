[
  {
    "idea": "Close the omitted rank-eight all-two slice with one tableau enumeration per content, then test its transposes separately.",
    "why": "This is the cheapest complete search: 3^7 gap vectors cover arbitrarily large λ. The reported evidence favors the conjecture; no proposal yet supplies a counterexample.",
    "compute": "Take ν=λ+(2^8), λ₈=μ₈=0, μ₁=4 and |μ|=16. Enumerate chains to μ adding eight horizontal two-strips. If consecutive strips have sorted box-row indices (a,b) and (c,d), their minimum required λ-gap is 0 if a<c and b<d, otherwise 1 if a<d, otherwise 2. Count chains by threshold vector; cumulative sums give every base coefficient. For each count of three, compute F(2) and, if needed, the rational hive dimension in each orientation. Clipping gaps at two preserves every stretch: ordinary scaling widens the rows and gaps together; transposed scaling, after undoing transposition, repeats each row vertically.",
    "progress_signal": "A base-three representative with F(2) outside {5,6} or four affinely independent rational hives certifies failure. In dimension at most two, F(0), F(1), F(2) settle that orientation. Do not discard a transpose merely because the original passes."
  },
  {
    "idea": "Project the seven defect classes onto common boundary variables for each of the eight unresolved unit-Weyl orbits.",
    "why": "This attacks the full remaining η=1 domain, not just a bounded sample. Three tableaux can occupy one, two or three locations; counting occupied locations instead of hives would miss cases.",
    "compute": "Use Horn-strict rank-eight targets with total wall cost ≤13, each side ≤9, nonconstant deficits and some δᵣ≥4. At η=1 require every non-Weyl slack ≥2 and skip previously covered cells. For each orbit, fix the seven defect slacks in turn to each unit vector. By exact integer projection, find boundaries admitting three distinct hives but not four, allowing multiple hives in the same class. Recount any survivor by the LR rule. If its three hives are noncollinear, maximize each unused defect slack over the rational fiber; otherwise go directly to the affine-dimension test.",
    "progress_signal": "A rational hive x positive at an unused location, with denominator q, gives a concrete failing stretch: qx is distinct from all binom(q+2,2) sums of the three noncollinear base hives. If this shortcut misses, four independent rational hives still suffice. An empty exact projection closes an entire orbit."
  },
  {
    "idea": "Peel a unit-Weyl row into rank-seven LR counts; prioritize cases with only three eligible corners.",
    "why": "Lower-rank enumeration is cheaper than full hive projection. In the detached three-corner family, one mixed coefficient decides every stretch, not just M=2.",
    "compute": "For λ=(L,α), μ=(U,β), ν=(L+U−1,γ), take U>β₁. Removing the M ones below row one gives F(M)=Σ_b c(Mα+b,Mβ;Mγ), where b≥0, Σbⱼ=M, and bⱼ≤M min(λⱼ−λⱼ₊₁,γⱼ−αⱼ). Test every base term and every doubled term, including mixed classes with a zero base parent. For the detached-bottom variant take λ=(α+1⁷,0), ν=(γ+1⁷,1), μ=(p,p,q,q,r,r,0,0), p>q>r>0. Keep c(α,μ−eᵢ;γ)=1 at all three corners i∈C={2,4,6}, then compute G=c(3α,3μ−Σᵢ∈C eᵢ;3γ).",
    "progress_signal": "In the top-row search, an exact base sum of three and doubled sum ≥7 certify failure. In the bottom-row search, G≥2 gives F(3)≥11: all ten corner allocations contribute, and the balanced one contributes twice. G=1 proves the binomial law: an allocation x injects into the t-fold stretch of G by adding t−xᵢ corner hives of each type, with t=max xᵢ; that stretch has count one."
  },
  {
    "idea": "Decide the unbounded prefix family δ=(s,2,3,t,3,2,s), first for η=s=1, then for η=s=2.",
    "why": "Only one coordinate of one tableau state can grow with t. A finite symbolic search therefore covers every t≥4, beyond the reported small-deficit exclusion.",
    "compute": "Set δ₀=δ₈=0 and νᵢ=λᵢ+μᵢ+δᵢ₋₁−δᵢ. After row i record unused copies of letters j≤i; their sum is δᵢ. At row four the first three counts sum to u≤3, so enumerate them and set the fourth to t−u. Every other state has total at most three. Consecutive states determine row multiplicities; impose nonnegativity, ballotness and column strictness as linear inequalities. Solve for exactly three valid paths under the residual rank-eight filters.",
    "progress_signal": "A satisfying assignment gives explicit partitions and three paths to recount, followed by a rational dimension certificate. Checked infeasibility excludes the stated family for all t, not merely up to a cutoff."
  },
  {
    "idea": "Search parity-matched midpoints on a unit Weyl facet, starting with the logged four-hive seed.",
    "why": "This reverses the search: a failing stretched count is guaranteed before spending time on the midpoint's base enumeration.",
    "compute": "For the logged seed a, W=λ₂+μ₁−ν₂ has value two. Enumerate feasible integral e on W=0 with e≡a modulo two, and test residual targets C=(a+e)/2. One hive at e translates the seed's four affinely independent hives to 2C. More generally, pair parity-matched endpoints on W=0 and W=2 having four integer hives each. Order both lists by one separating linear functional; traversing the first list with the second fixed at its minimum, then the second with the first fixed at its maximum, gives seven distinct sums at 2C.",
    "progress_signal": "An exhaustive count of three at C finishes the certificate. The fixed-seed version gives F(16)≥165>153 by taking eightfold sums of the four independent hives; the two-list version gives F(2)≥7. A negative bounded endpoint search excludes only the tested pairs."
  },
  {
    "idea": "Generate rank-nine ribbons with base coefficient three by descent-set multiplicity.",
    "why": "This moves beyond the rank-eight screens without searching blindly for small base coefficients: the descent rule selects coefficient three by construction.",
    "compute": "Enumerate standard tableaux by outer-corner growth, grouping by shape μ and descent set S. Retain groups of size three. Let a be the composition with partial sums S and n its length; start at n=9 with length(μ)≤n. Set λₙ=0, λᵢ−λᵢ₊₁=aᵢ₊₁−1 and νᵢ=λᵢ+aᵢ. The base skew shape is a ribbon. At M=2 count ordinary LR tableaux of the stretched shape: the overlaps now have width two, so the original ribbon descent count cannot be reused.",
    "progress_signal": "Record the boundary and three base tableaux, then an exact doubled discrepancy or four independent rational hives. If the dimension is at most two, the doubled count decides the individual triple."
  },
  {
    "idea": "Tighten one gap of a rank-nine four-tableau fiber while retaining a doubled witness from the deleted tableau.",
    "why": "This is a finite higher-rank search with a cheap local test. A successful cut supplies seven explicit doubled tableaux without enumerating the doubled fiber.",
    "compute": "Use row widths wᵢ∈{1,2}, λ₉=0, gaps from 0 to wᵢ₊₁, ν=λ+w a partition, and contents of size Σwᵢ. Keep fibers with exactly four affinely independent LR row-count arrays. Lower one positive gap by one, preserving both partitions. No tableau enters. If precisely A,B,C survive and D is deleted, test D+X against the doubled new boundary for X∈{A,B,C}.",
    "progress_signal": "A passing D+X lies outside the affine plane of the six pair sums of A,B,C. The cut boundary, exhaustive base count and seven doubled arrays certify F(1)=3 and F(2)≥7."
  },
  {
    "idea": "At η=2, search for a doubled defect profile that no pair of base tableaux can produce.",
    "why": "Defect profiles distinguish a seventh tableau using a small block of entries. This is more selective than searching for a fractional vertex, which alone proves nothing.",
    "compute": "Start with δ₁=2: classify each base tableau by the two rows containing its delayed ones, counting multiplicities within all 28 profiles. Seek three noncollinear base arrays and a doubled array with one delayed one in each of four distinct rows. Reject the doubled profile if any of its three pairings consists of two realized base profiles. A second exact template uses δ₄=2: in the block of rows >4 and letters ≤4, require the three base profiles to be 2eₐ,2e_b,2e_c at three corners of a rectangle, and the doubled profile to have one at all four corners. Impose the residual target filters and exhaustive base count by integer feasibility and projection.",
    "progress_signal": "For either template, retain the boundary, exact base enumeration and doubled array. The six base pair sums are distinct, and the doubled defect profile differs from all six."
  },
  {
    "idea": "Add two coefficient-two fibers with the same primitive hive displacement to target three collinear base hives.",
    "why": "The defect-profile test needs noncollinear base points. Matched segments deliberately reach the complementary case, although finding matching summands is more expensive.",
    "compute": "Group exact two-hive fibers with δ₂=1 by displacement up to sign. Write a matching pair as {p,p+v} and {q,q+v}; impose η=2 and the residual wall-cost and deficit filters only on the sum boundary B. With H=p+q, enumerate the integer fiber at B and require exactly H,H+v,H+2v. At 2B there are five known points on that line. Search for two more integer hives, or compute the rational affine hull at B directly.",
    "progress_signal": "Two additional doubled hives give F(2)≥7. Four independent rational hives at B certify failure even if F(2) is conventional. In a planar fiber, proving H+v is relatively interior also gives F(2)≥7 by reciprocity."
  }
]
