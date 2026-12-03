[
  {
    "idea": "Test two commuting omissions in E₆ and E₇: take w=w₀s₂s₄ and J=S∖{s₂,s₄}, in the paper’s numbering. Look for positive witnesses where one reflection accounts for both omissions.",
    "why": "For v≤w put a=w₀v and Bᵢ(a)={t∈T : taωᵢ=ωᵢ}. Since s₂ and s₄ commute, s₂s₄≤a exactly when both generators occur in its support. Thus q_w(v)=2−|B₂(a)∪B₄(a)|. Each set has at most one reflection. A zero start needs two distinct reflections; a positive witness can have both sets nonempty but equal. This mechanism is invisible at colength one.",
    "compute": "For each positive root β supported on both nodes, take a to be the minimal representative of s_βW_J and z=w₀a. Then B₂(a)=B₄(a)={s_β}, so d_w(z)=ℓ(w)+1. Mark all maximal x≤such a z by descending quotient covers. The quotients have only 2,160 and 40,320 elements. At each marked zero start, enumerate all 36 or 63 actual left reflections, retaining x<tx≤w with every J-right descent.",
    "progress_signal": "Record the minimum number of positive eligible neighbors over marked zero starts, separately from an empty set of starts. A minimum of zero gives an explicit root β, witness z, and complete neighbor certificate; a positive minimum excludes this mechanism for the tested tops."
  },
  {
    "idea": "Hide the two known affine A₂ detectors on opposite sides of a descending block in affine A₅. In period-six window notation take J={s₁,s₂}, x=[7,4,3,−1,8,0], and base top w*=[14,7,3,−2,−1,0].",
    "why": "Embed the active A₂ strands on residues 2,4,5, with generators r₀=t₅,₈, r₁=t₂,₄, r₂=t₄,₅. The two reflections corresponding to the logged detectors now change the middle entry of [7,4,3] from 4 to 2 or 8. Their actual endpoints therefore lose s₂ or s₁ respectively. This establishes loss of maximality, not preservation of positive defect; the ambient degrees are the test.",
    "compute": "Take w=max(h w* W_J) for every ambient h of length at most two, retaining x≤w. At v=x and each upward neighbor, count all tₐ,ᵦv≤w by the subword test. It suffices to take 1≤a≤6, a≢b mod 6, and 0<b−a≤ℓ(v)+ℓ(w): moving a to b takes at least b−a simple steps. No projected endpoint is used.",
    "progress_signal": "Seek d_w(x)=ℓ(w) and at least one positive upward endpoint, but none whose first three entries are decreasing. The positive endpoint itself is the required witness, even if nonmaximal. By ordinary affine-A Lookup, this screen misses no decisive pair among these fixed starts and tops."
  },
  {
    "idea": "Search intersections of distinct rationally singular components, rather than points below one prescribed apex. Exhaust F₄ and D₅ tops of colength at least three.",
    "why": "The second paper gives a reason to target intersections: when Pₑ,𝑤=1+qʰ and R is the rationally singular ideal, its Lemma 2.6 gives q_w(v)=ℓ(w)−2h−d_R(v) for v∈R, where d_R counts reflection neighbors in R. Extra neighbors from a second component can therefore give zero defect at an intersection even though both component maxima have positive defect. The search need not assume the KL hypothesis.",
    "compute": "Build principal ideals as bitsets and compute every d_w(v) by intersecting I_w with the full reflection-neighbor set of v. By (1.1), the component maxima are exactly the Bruhat-maximal positive vertices. For each zero x below two distinct maxima, use J=D_R(x)∩D_R(w), the largest possible common right-descent set. Test every actual positive upward endpoint y for J⊆D_R(y); if one passes, it also passes for every smaller J.",
    "progress_signal": "Count zero starts below two maxima and how many have every positive neighbor missing a common descent. For any such hit, output the two maxima, x,w,J, and the full eligible-neighbor degree list. If there are no such starts or all have detectors, that rules out the intersection mechanism in the scanned range."
  }
]
