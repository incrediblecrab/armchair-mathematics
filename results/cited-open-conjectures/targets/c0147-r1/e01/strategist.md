[
  {
    "idea": "Test a short dominance interval with several competing box moves: μ=(4a,3a,2a,a), λ=(4a−2,3a−1,2a+1,a+2), for 2≤a≤8 and k=2,3,4.",
    "why": "The first three dominance-prefix gaps are 2,3,2. This gives several routes from μ to λ whose contributions can cancel, but at most 3·4·3=36 intermediate partitions, even at size 80.",
    "compute": "In four variables use the triangular Macdonald operator D=Σ_i (∏_{j≠i}(t x_i−x_j)/(x_i−x_j))T_{q,i}, where T_{q,i} replaces x_i by qx_i. Set t=q^k and solve D Pμ=(Σ_i q^{μ_i}t^{4−i})Pμ over Q(q), with leading monomial coefficient 1. Only the interval [λ,μ] is needed. Multiply by the normalized cell product from (1.1) and by Δ=∏_{i<j}(x_i−x_j); extract the monomial with exponent λ+(3,2,1,0).",
    "progress_signal": "A negative integer coefficient of q^d in that extraction certifies the explicit tuple (μ,λ,k,d). Four variables suffice because λ has four parts."
  },
  {
    "idea": "At k=2, search immediately inside a Schur-support boundary: μ=(a,b,2,2,1), 6≤a≤8, 4≤b≤5, and λ=(u,v,1^h)≤μ of the same size with u≥v≥2 and h=6 or 7.",
    "why": "On the plethystic alphabet x+y−z, two horizontal-strip removals leave a partition ν. The paper's evaluation formula gives Jν[−z]=z^{|ν|}∏_{(i,j)∈ν}(t^i−q^{j−1}). At t=q² this vanishes if ν₁>2, so the z-degree is at most 2+2+2+2+1=9. The selected tails probe the last two possible degrees after removing a quadratic factor.",
    "compute": "Compute Jμ[x+y−z] by branching Pμ twice in the single letters x,y, using the displayed product divided by ν's cell product for the residual Pν[−z]. Restore μ's cell product and divide by (1−q)^{|μ|}(x−z)(y−z). This is exact: the one-row Schur term is absent by dominance, and each surviving s_(u,v,1^h)[x+y−z] equals (x−z)(y−z)(−z)^h s_(u−1,v−1)(x,y). Read the coefficient in this two-variable Schur basis.",
    "progress_signal": "Start with μ=(7,5,2,2,1) and λ=(6,5,1^6) or (5,5,1^7). A negative q coefficient after extracting (−z)^h certifies failure; a negative sign before that extraction does not."
  },
  {
    "idea": "Test unbounded positive k near the degree where a new t-layer starts contributing. Fix μ=(4,3,2) and try λ=(3,2,2,1,1), (3,3,1,1,1), and (2,2,2,2,1).",
    "why": "Signed terms of the bivariate Schur coefficient enter the normalized q coefficient at thresholds d=jk+i. A scan at small k does not settle what happens near those thresholds for larger k, but each fixed offset can be tested for every large integer k at once.",
    "compute": "Compute B=[s_λ]Jμ=Σ b_ij q^i t^j exactly via (2.3)–(2.4), skipping B=0. Put W=deg_q B. For each t-layer m and −W≤r≤W, set d=mk+r≥0. The exact coefficient is Σ_{i+kj≤d} b_ij binom(8+d−i−kj,8), since |μ|=9. For k>2W the contributing index set is fixed, so this is a polynomial in k of degree at most eight. Isolate its real roots and test its negative intervals for integers; check 1≤k≤2W directly.",
    "progress_signal": "An integer k in a negative interval gives a certificate by substitution into the binomial sum. If none exists, these threshold windows are ruled out for all positive k for the tested pairs, not merely up to a cutoff."
  }
]
