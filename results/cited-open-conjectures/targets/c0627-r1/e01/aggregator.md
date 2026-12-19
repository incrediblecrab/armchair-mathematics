[
  {
    "idea": "Search the reflected-simplex families first. Take q=2^n, odd 5≤r<q, k=r, and simplex points a₀=0, aⱼ=eⱼ in rank r−1. Use pairs (aᵢ,0),(−aᵢ,1) with equal caps mᵢ<q and two marked types of caps b,c<q. Require total length r(2q−1). This is the reflected-coordinate construction in affine coordinates; the change of frame is invertible because r−2 is odd.",
    "why": "The unmarked core misses the target for an exact reason: the two layers must contribute equal counts at every simplex point, and the upper-layer count must be divisible by q. The resulting length is divisible by 2q, unlike rq. Testing whether the marks repair this costs only O(r(b+1)(c+1)).",
    "compute": "For s,t selected marks, let (p,α) be their total, L=rq−s−t and C=−α mod q. The lower-minus-upper differences satisfy dⱼ≡−pⱼ for j>0 and d₀≡L−2C−Σⱼ₍ⱼ₎dⱼ mod q, where the sum is over j>0. Among lifts |dᵢ|≤mᵢ minimize B=Σ|dᵢ| subject to Σdᵢ≡L−2C mod 2q; only two residue states are needed. The marks work iff B≤min(L,2Σmᵢ−L). For the independently capped two-axis-class variant with extra pair (1⃗,0),(−1⃗,1), group the axes by class and difference lift. For fixed lifts the upper counts fill the entire interval [Σmax(0,−dᵢ),Σmin(Bᵢ,Aᵢ−dᵢ)]; test whether (rq−Σdᵢ)/2 lies in it and is divisible by q.",
    "progress_signal": "Skip the fully saturated symmetric core: with one mark, L is odd, so some difference residue is nonzero and can switch lifts to meet the mod-2q condition. Its cost is at most (r−1)q/2+q−1≤2r(q−1)−L. Search deficient cores; failure of every marked-count pair certifies indexed count zero."
  },
  {
    "idea": "Merge the odd-q antipodal searches. Take q=3^n, odd 5≤r<q, 3∤r, k=r, and mᵢ<q copies of each ±eᵢ. Fill to r(2q−1) with either two signed diagonal pairs or, at r=5, three positive cyclic shifts of v=(1,a,b,c,d).",
    "why": "Every unmarked zero sum has even length, whereas rq is odd. Thin axes can prevent the defects from repairing this obstruction. Both proposals have the same exact interval test.",
    "compute": "For defect imbalances dⱼ with positive/negative caps Pⱼ,Bⱼ, put C=Σ|dⱼ| and J=Σmin(Pⱼ−max(dⱼ,0),Bⱼ−max(−dⱼ,0)). For positive-only defects set Bⱼ=0. Minimize D=Σ|δᵢ| over |δᵢ|≤mᵢ, δᵢ≡−Σdⱼvⱼᵢ mod q, D≡rq−C mod 2. A two-state parity DP suffices. The imbalance works iff C+D≤rq≤C+2J+2Σmᵢ−D. For two diagonals with m₁=1 and both first entries (q−1)/2, only d₂≡2δ₁−d₁ mod q need be tried, giving O(rq) work. For three shifts the same inequalities give fixed-dimensional integer feasibility.",
    "progress_signal": "A concrete starting profile for the three-shift search is q=27, m=(9,9,26,26,26), P=(26,26,21). It has length 265; it is not a counterexample without a specified v and infeasibility for every imbalance."
  },
  {
    "idea": "Search capacitated K₆ edge sequences at r=k=5, q=3^n, n≥2. Use mᵢⱼ<q copies of eᵢ+eⱼ, with e₆=0 and Σmᵢⱼ=10q−5.",
    "why": "This has the clearest independently checkable negative certificate: a list of failed graph cuts. Its size does not grow with q. Boolean coordinates already exclude q-term zero sums.",
    "compute": "Enumerate nonnegative six-tuples h of sum 10. A target selection is exactly a multigraph factor with degrees fᵢ=qhᵢ: the edge count forces the sixth degree once the first five are fixed. Discard degree overflows. For every remaining tuple apply Tutte's f-factor criterion, testing disjoint A,B for f(A)+Σᵥ∈ᴮ(deg(H−A,v)−fᵥ)<τ, where τ counts components K outside A∪B with f(K)+edges(K,B) odd.",
    "progress_signal": "One violating cut or degree overflow for each of at most 3003 tuples proves the indexed count is zero. One feasible factor rules out the profile. The finite cut predicates also permit exact projection onto q before intersecting with powers of three."
  },
  {
    "idea": "Merge the dyadic four-axis lift proposals. At r=k=5, q=2^n≥8, lift 0 and the four singletons at height zero and the six edges eᵢ+eⱼ at heights hᵢⱼ. Use caps q−1−δᵥ with Σδᵥ=q−6. Search odd total edge height, or the q≥16 special case with one edge capped at five and an odd height on another edge.",
    "why": "Both variants exclude q-term zero sums and the selection of q/2 copies of ten types. They use the same 256 small integer systems; there is no need to search them independently.",
    "compute": "For d∈{0,1,2,3}⁴, choose six edge counts y. The singleton counts are xᵢ=qdᵢ−Σⱼyᵢⱼ and the origin count is z=5q−Σxᵢ−Σy. Enforce all caps and Σhᵢⱼyᵢⱼ=qb for integer b. These are exact feasibility tests in seven integer variables after substitution.",
    "progress_signal": "All 256 systems infeasible certifies zero. In the five-copy-edge case, a feasible selection avoiding that edge prunes every higher dyadic lift of the heights: doubling the counts preserves feasibility."
  },
  {
    "idea": "Search quotient lifts at r=k=5, q=4R with R=2^a≥16. Take five zeros and q−1 copies of each eᵢ and each 4vⱼ, where V has five distinct nonzero columns over Z/R and its entry sum is 2 mod 4.",
    "why": "Reduction modulo 4 forces all selected basis counts. There is also a cheap exact rejection filter before integer programming: two columns differing in at least two coordinates modulo 2 already force a target subsequence.",
    "compute": "Write the five lifted counts as zⱼ+Rhⱼ with 0≤zⱼ<R, 0≤hⱼ≤3. The basis counts are 4tᵢ, where t=[−Vz] mod R. Test 4Σt+Σz+RH+u=20R with 0≤H≤15 and 0≤u≤5; every such H is realizable. Use t+Vz=Rd with integer carries for fixed-dimensional feasibility.",
    "progress_signal": "For the filter, set z=R/2 on the two differing columns and zero elsewhere. If their parity distance is w≥2, take u=0 and H=19−2w, which is attainable. Search only matrices surviving this filter; infeasibility of the full system is the certificate."
  },
  {
    "idea": "Search ten-heavy-vertex Boolean five-cubes at r=k=5, q=2^n. Keep the two distinct defect profiles: ten heavy vertices containing 0 and the basis, with deficits totaling D≤q/2−6 and one outside vertex of cap 5+D; or ten saturated vertices disjoint from the basis, plus the five basis singletons. Require odd heavy incidence in some coordinate.",
    "why": "Both profiles have length 10q−5 and exclude the constant q-term and uniform half-block constructions. The first is cheap per profile; the second admits one finite automaton for all exponents of a fixed support.",
    "compute": "For the first profile enumerate coordinate totals qc, c∈{0,…,5}⁵. Choose counts of the five nonbasis, nonorigin types; coordinate totals force the five basis counts and length forces the origin count. Check all caps. For the singleton profile, start a carry at (|J|,ΣJ) for each singleton subset J. One binary digit chooses a heavy subset E and sends the carry to (carry+Σᵥ∈ᴱ(1,v))/2 only when integral. After n digits accept exactly if the length carry is 5.",
    "progress_signal": "No feasible carry branch, or no accepting digit path, proves zero over the integers, not merely evenness of the indexed count. Repetition of the reachable-state set classifies all subsequent exponents for that singleton profile."
  },
  {
    "idea": "Test weighted ternary cyclic pairs with rank-one marks. For q=3^n, odd 5≤r<q, 3∤r, k=r, use q−1 copies each of eᵢ and −aᵢeᵢ+(q/3)cᵢeᵢ₊₁, with aᵢ≡1 mod 3 and cᵢ∈{0,1,2}; add r marked terms λⱼv with unit λⱼ.",
    "why": "This perturbs the odd-length antipodal obstruction while retaining a transfer matrix of size three, independent of both rank and exponent. The marks need only one residue and a length.",
    "compute": "Compute Mₕ(z)=[Yʰ]∏(1+zY^λⱼ) modulo Y^q−1. For fixed h, transition s→t by trying second-type counts 0≤y<q with y≡t mod 3. The basis count is forced to x=[aᵢy−(q/3)cᵢ₋₁s−hvᵢ] mod q. Add binom(q−1,x)binom(q−1,y)z^(x+y) to the entry Tᵢ(s,t).",
    "progress_signal": "The exact indexed count is [z^(rq)]Σₕ Mₕ(z) tr(T₁⋯Tᵣ). A zero coefficient at a specified tuple is decisive; truncation above rq does not change it."
  },
  {
    "idea": "Use a reusable ternary digit search for twisted double bases at r=k=5. For q=3^n≥9, take q−1 copies of each eᵢ and each column of A, plus the five marks eᵢ+eᵢ₊₁. Column i is −eᵢ+bᵢeᵢ₊₁+cᵢeᵢ₊₂ with bᵢ,cᵢ∈{−1,0,1} and det(A) nonzero mod 3.",
    "why": "The untwisted unmarked sequence is only five terms short and misses every odd zero-sum length. Unlike a separate search at each q, the small-coefficient twists give an exponent-independent transition graph.",
    "compute": "For each marked subset J start at horizontal and length carries (h,t)=(ΣJ,|J|). Choose a ternary digit vector v for the second basis; u=[−h−Av] mod 3 forces the first-basis digits. Transition to ((h+u+Av)/3,(t+Σu+Σv)/3) if the length division is integral. After n steps accept t=5 with unrestricted h. The carries stay in [−3,3]⁵×[0,10].",
    "progress_signal": "An empty accepting layer at explicit A,n proves zero. For fixed A, stop after a reachable-set repeat rather than imposing a speculative exponent cutoff."
  },
  {
    "idea": "Test the dyadic five-cycle complement support at r=k=5, q=2^n≥8: use 0,u=1⃗,e₁ and the ten types vᵢ=eᵢ+eᵢ₊₁, u−vᵢ. Give each a positive cap below q, totaling 10q−5.",
    "why": "The edge directions span the even-coordinate-sum subgroup. Complement pairs and the odd coset allow a search with only three integer unknowns per coordinate-total branch.",
    "compute": "For coordinate totals qλ with λ∈{0,…,5}⁵, let h,s count u,e₁ and Y count all complements. Solve dᵢ+dᵢ₋₁=qλᵢ−Y−h−s·1ᵢ₌₁ around the odd cycle; the rational solution is unique and must be integral. Complement count i ranges from max(0,−dᵢ) to min(m_{u−vᵢ},m_{vᵢ}−dᵢ). Require nonempty intervals whose endpoint sums bracket Y, and require 5q−h−s−2Y−Σdᵢ to fit the origin cap.",
    "progress_signal": "Infeasibility in all branches proves zero. Because the branch coefficients are fixed, the existence of caps with no feasible branch is also a Presburger predicate in q; exact elimination can rule out an entire exponent family."
  },
  {
    "idea": "Search the rank-six product support A×A, A=(000,011,101,110,111), at r=k=6, q=2^a≥4. Use a 5×5 cap matrix M with entries below q and total 12q−6.",
    "why": "The factors each have only one free margin residue. The potential obstruction is incompatibility between two individually admissible margins, which integral flow cuts detect exactly.",
    "compute": "Put s=(−1,1,1,1,−2). Enumerate nonnegative five-part compositions d,e of 6 and write margins R=qd+su, C=qe+sv for 0≤u,v<q. Require nonnegative margins and R(I)−C(J)≤Σᵢ∈ᴵ,ⱼ∉ᴶ Mᵢⱼ for all row and column subsets. Splitting u modulo 6 makes rounding every bound on v affine in the remaining integer parameter, since its nonzero coefficients have magnitude at most three.",
    "progress_signal": "An empty integer interval in every branch certifies zero. Any surviving pair of margins yields an actual selection by integral max-flow, not merely a relaxation."
  },
  {
    "idea": "Merge the two cyclic rank-two atom proposals. For q=2^a≥4 and odd r=k≥5 with (2q−1)∤r, use either a repeated matrix period or the word (AB)^mC of length r. On link (i,i+1), use q−1 copies of each column of its invertible matrix D and one column-sum mark; require the columns and their sum to have both entries nonzero.",
    "why": "Whole atoms cannot attain rq. Both word families have exactly the same partial-atom cancellation test; the q-state transfer is most attractive for small q and long repeated words.",
    "compute": "For carries s,t mod q and mark flag ε∈{0,1}, take (x,y)=[D⁻¹(−s,t)−ε(1,1)] mod q. Add binom(q−1,x)binom(q−1,y)z^(x+y+ε) to T_D(s,t). Extract [z^(rq)]tr(∏T_D) in word order, using polynomial powering for repeated runs.",
    "progress_signal": "A zero coefficient certifies the specified word; a positive coefficient rules it out. At fixed q and period, closed-walk lengths and degree sums form an effectively semilinear set, so repeat counts can also be classified exactly."
  }
]
