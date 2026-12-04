[
  {
    "idea": "Test the binary Golay quotient in C₄⊕C₂⁸ first: D=T=12 and L=23.",
    "why": "One linear system decides every high-bit lift of a fixed projection. The Golay minimum distance of seven already rules out every projected four-term zero sum. This is a cheap exact test, not a certified counterexample.",
    "compute": "Set sᵢ=Xⁱ mod (X¹¹+X⁹+X⁷+X⁶+X⁵+X+1), 0≤i<23. For a triple a,b,c, quotient by span(sₐ+s_b,s_b+s_c) to obtain columns vᵢ. Enumerate the weight-12 masks w among the 2¹⁴ vectors satisfying Σwᵢvᵢ=0. For each nonzero binary functional f on the quotient, impose h·w=1+(Σwᵢf(vᵢ))/2 mod 2, dividing the even integer before reduction.",
    "progress_signal": "Inconsistency excludes all 2²³ lifts for that triple and f. A solution gives columns (f(vᵢ)+2hᵢ,u(vᵢ)), where u completes f to coordinates; N₁₂ is exactly the number of violated equations."
  },
  {
    "idea": "Exhaust the two oppositely oriented six-cycles in C₉⁵.",
    "why": "There are only 116,424 capacity pairs, all at the required length 85, and none admits a nine-term zero sum. Unlike the excluded antipodal tables, the two orientations have separate capacities and must match each other's margins.",
    "compute": "Use positive arcs eᵢ−fⱼ for j≠i and negative arcs fⱼ−eᵢ for j≠i+1, modulo three. Cap each arc at eight; use positive total 42 and negative total 43. For each orientation A tabulate F_A(s,h), weighting each size-s selection by the product of its cell binomials and recording unsigned row and column margins h modulo nine. Reuse the 462 positive and 252 negative tables.",
    "progress_signal": "A shared margin at lengths 9a and 45−9a rejects the pair immediately. Otherwise the exact certificate is N₄₅=ΣₐΣₕ F_P(9a,h)F_M(45−9a,h)=0, with 1≤a≤4."
  },
  {
    "idea": "Merge the short-tag antipodal searches in C₉⁵⊕C₃². Start with connected 13-cell supports having eight capacities of 8 and five of 5.",
    "why": "Here D=T=45 and L=89. The untagged exclusions do not decide whether a projected witness cancels two cell tags. The 13-cell version has only 99,463 candidate codimension-two kernels per support. The larger 19-cell profile is worth testing next because it provably has no tag-independent witness.",
    "compute": "For base-label matrix A and capacities x, retain r∈ker(1;A) over F₃ exactly when y=r+3z satisfies 0≤y≤x, Σy=45 and Ay=0 mod 9. Reject if r=0 is retained; otherwise seek a codimension-two kernel disjoint from the retained set. For the 19-cell variant use eight full cells in columns +e₃,+e₄, one capacity 5 in +e₅ and ten capacities 2. For the two-mark variants, use the cheaper equivalent test: fix both marked usages in {0,3,6} and test residual margins by integral flow.",
    "progress_signal": "A disjoint kernel gives explicit tags by extending its quotient map to the cell space. Publish the capacities and tags with indexed N₄₅=0. For two marks, one violated cut per admissible residual-margin case is an equivalent certificate."
  },
  {
    "idea": "Merge the C₈³⊕C₂ six-block searches with four free terms; test the singular cores first.",
    "why": "The singular family has only 4,096 cores, and its unperturbed long coordinates already miss both 8 and 24. The invertible variant tests a different gap in the log: prescribed atom singletons were excluded, arbitrary replacements were not.",
    "compute": "Use seven copies each of (eᵢ,0) and (Aᵢ,bᵢ). First set Aᵢ=(1,1,1)−eᵢ+4Eᵢ with binary Eᵢ; then test lifts of the binary columns 110,101,111. Compute indexed core counts F(t,h). Reject a core hitting 8 or 24 at zero. Grow an unordered quadruple R, rejecting it whenever an indexed subset J has F(8−|J|,−σ(J)) or F(24−|J|,−σ(J)) positive.",
    "progress_signal": "At L=46 the k=3 sieve makes the 8-test lossless. A surviving quadruple gives the exact certificate N₂₄=Σ_{J⊆R}F(24−|J|,−σ(J))=0, including repeated appended terms."
  },
  {
    "idea": "Test the quadratic-sign cube in C₃⁷ by reusing one small kernel across all multiplicity profiles.",
    "why": "The labels have no three-term zero sum under the multiplicity cap. There are just 5,005 six-character choices before the spanning test, 6,561 kernel vectors per spanning choice, and 800 profiles. A single witness can reject many profiles at once.",
    "compute": "Index columns by x∈F₂⁴. Use six distinct spanning nonconstant signs (−1)^(a·x) and the seventh sign (−1)^(x₁x₂+x₃x₄), read modulo three. Enumerate ker(1;g) over F₃. Keep least-residue vectors c with integer sum 15 and reject every profile m≥c with entries at most two and sum 29.",
    "progress_signal": "An unrejected profile gives N₁₅=Σ_{c≤m, Σc=15}∏ᵢ binom(mᵢ,cᵢ)=0 at D=T=15 and L=29. Covering all 800 profiles excludes that character choice."
  },
  {
    "idea": "Use quotient masks for both C₄³⊕C₂² lifts: five tripled fibres first, then the punctured binary grid.",
    "why": "Both have D=T=12 and L=23. The tripled-fibre construction yields forced linear equations before any high-bit search; the grid instead gives one fixed SAT instance with no outer fibre-label enumeration.",
    "compute": "For triples over P={000,100,010,001,111} and one singleton over every binary long residue, use distinct short labels wherever fibres share a long residue. For each quotient-zero parity mask M, set c=Σ_{i∈M}aᵢ/2 mod 2 and j=(12−|M|)/2. A hit exists exactly when c+Σ_{i∈M}uᵢ is a sum of j distinct points of P. At |M|=6,8 the only missing value is zero, so solve those equations first. For the grid, use F₂²×(F₂³ minus {000,111}) minus (00,100); forbid Σuᵢ=Σaᵢ/2 on every quotient-zero mask of size 4 or 12.",
    "progress_signal": "An inconsistent mask system excludes a whole projection. For a surviving assignment, publish the lifted fibres and indexed N₁₂; on the grid this is simply the number of size-12 masks satisfying the forbidden equality."
  },
  {
    "idea": "Search nonadditive high digits on the four chords of a connected 13-cell antipodal support in C₉⁵.",
    "why": "This retains the log's sparse-support priority without relying on the unidentified previous labels. Only four cell residues control each twist, and one histogram tests all twist matrices for a fixed table.",
    "compute": "Use positive capacities at most eight totaling 85, fix a spanning tree, and add 3vⱼ to chord j. For each size-45 bounded selection y with signed base sum s divisible coordinatewise by three, record its chord residues u and carry w=s/3 mod 3 in H(u,w), weighted by ∏ binom(xₑ,yₑ). Fixed integer margins and chord counts determine tree counts uniquely by leaf removal.",
    "progress_signal": "H(0,0)>0 excludes every twist immediately. Otherwise seek a five-by-four ternary matrix V with N₄₅=ΣᵤH(u,−Vu)=0. The capacities, tree and V then specify both the sequence and its certificate."
  },
  {
    "idea": "Merge the banded-matrix and opposite-tree perturbations of two doubled bases in C₃⁷.",
    "why": "After a basis change both give the same 28-term core: two copies each of eᵢ and −Meᵢ. A cheap additional filter is available: if eᵢ+Me_{π(i)} form a basis for some permutation π, taking two terms per matched pair realizes every sum at length 14, ruling out every final term.",
    "compute": "Start with invertible cyclic band matrices (My)ᵢ=yᵢ+aᵢyᵢ₋₁+bᵢyᵢ₋₂ for nonconstant sign pairs; then use relative basis matrices of the two K₄,₄ spanning trees. For each y∈{0,1,2}⁷ set x=[h+My]₃. Accumulate Cₜ(h) with weight ∏ binom(2,xᵢ)binom(2,yᵢ) when Σ(xᵢ+yᵢ)=t. Test C₁₅(0) before computing other layers.",
    "progress_signal": "Only a core with C₁₅(0)=0 and a hole C₁₄(h)=0 survives. Appending −h then gives indexed N₁₅=C₁₅(0)+C₁₄(h)=0 at length 29."
  },
  {
    "idea": "Lift individual vertices of the capped cube in C₉⁴ rather than rechecking the unlifted cube.",
    "why": "At D=33, T=36 and L=68, the specified capacities defeat the cheapest lift-independent obstruction: identical-term triples alone cannot supply either a 9-hit or a 36-hit. The packet sumsets are small enough to precompute exactly.",
    "compute": "Give capacity eight to F={0,e₁,e₂,e₃,e₁+e₂,e₁+e₃} and two to the other ten binary vertices; label v by v+3hᵥ. For t=9,36 write counts as r+3z with ternary least residues r and 0≤z≤2 supported on F. For each admissible r compute j=(t−Σr)/3, c=Σrᵥv/3, and Pⱼ={Σzᵥv mod 3:Σz=j}. Impose −c−Σrᵥhᵥ∉Pⱼ whenever j and c are integral and 0≤j≤12.",
    "progress_signal": "These constraints decide all lifts, not just packet selections. The k=4 sieve justifies rejecting a 9-hit. A satisfying assignment gives 16 explicit labels to certify by indexed N₃₆=0."
  },
  {
    "idea": "Keep the reverse CRT fibre search in F₂⁴⊕F₃² as the mixed-exponent alternative.",
    "why": "The outer search is large, but one binary linear system handles every last-bit assignment of a fixed projection. A length-34 miss at T=18 suffices: D≤17 by extracting four ternary zero sums of length at most three from 17 terms, then a fifth from the remaining five or more. The five binary block sums are dependent.",
    "compute": "Put 11,8,8,7 terms over ternary points 00,01,10,11. Fix three binary bits per term and solve for the last bits z. Test a candidate lift by indexed length-18 DP. Each zero-sum witness I imposes Σ_{i∈I}zᵢ=1 mod 2 on every successful lift of that projection; add the equation and repeat.",
    "progress_signal": "Each witness raises rank or proves inconsistency, so at most 35 DP calls decide a fixed projection. Only an explicit 34-term lift with N₁₈=0 refutes the conjecture; inconsistency excludes that projection alone."
  }
]
