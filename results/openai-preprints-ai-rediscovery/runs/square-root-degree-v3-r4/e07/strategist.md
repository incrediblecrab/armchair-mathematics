[
  {
    "idea": "Prove P by simulating the bias curve rather than computing f. Let q(p)=Pr[f=1] when each sign is +1 with probability p. Seek a simulation of q(1/4+p/2) using m=O(d·polylog(n+2)) independent p-coins.",
    "why": "The simulation exists exactly when all degree-m Bernstein coefficients lie in [0,1]: after seeing r heads, accept with probability equal to coefficient r. At p=1/2 the coin score has variance 4m and the output has variance at most 1/4, so |L|/2=|q′(1/2)|/2≤√m. Applied to composition powers, the polylogarithmic loss grows only polynomially in the iteration count. This excludes every strict balanced seed and hence proves P by the antipodal lift. The simulator need not determine f on its input, so query-cost obstructions do not apply.",
    "compute": "For each six-input cubic bias profile and its first four composition powers, smooth only after composition. If the smoothed polynomial is Σ c_j p^j, compute b_r=Σ_j c_j·choose(r,j)/choose(m,j) exactly. Binary-search the least feasible m: degree elevation preserves feasibility, and the original arity always suffices.",
    "progress_signal": "Formalize the Bernstein-simulation implication independently of the conjectured bound. Report the worst m/d^k at each power k, with an explicit offending coefficient at m−1; this distinguishes actual simulation cost from a loose analytic estimate."
  },
  {
    "idea": "Construct a septic counterexample by overlapping antipodal cylinder flips on 16–18 coordinates, without requiring the flipped cylinders from different steps to be disjoint.",
    "why": "Choose eight coordinates T and a pattern σ on which the entire cylinder has constant value b. For antipodal f, the opposite cylinder has value −b. Flipping both adds an odd function of eight variables, hence preserves degree ≤7 and antipodality. The exact gain is ΔL=−b·Σ_{i∈T}σ_i/64. Neutral moves matter: starting from majority on seven bits, four old + signs and four fresh − signs give a legal flip that transfers singleton weight to four new coordinates at no loss.",
    "compute": "Use bitsets to test cylinder constancy and beam-search from padded majority-seven and dictators. Keep distinct singleton profiles at equal score and allow short downhill paths. Store each accepted move as (T,σ,b), so the construction can be replayed rather than trusted to the optimizer.",
    "progress_signal": "A trace reaching 64L≥170 gives L²>7 and therefore a balanced amplifying seed. Even below threshold, the best trace gives an exact, replayable lower bound; a stalled search is not an upper bound."
  },
  {
    "idea": "Search for a counterexample by changing the binary linear coordinates of a fixed balanced truth table. Start with F=Maj₃(h,h,h) on three disjoint blocks, where h is six-bit majority with an arbitrary antipodal tie rule.",
    "why": "For a basis B of Walsh masks, an invertible XOR recoding followed by sign flips gives L=Σ_{b∈B}|F̂(b)| and d=max_{a∈supp F̂} wt_B(a). Here the maximum basis sum is exactly 45/16: each h attains the six-bit absolute bound 15/8, and at every magnitude threshold a three-block coefficient is no larger than each of its three single-block projections. Thus triple masks add no rank beyond those projections at that threshold. Since (45/16)²<8, only bases giving degree ≤7 need inspection.",
    "compute": "Enumerate the 2^10 antipodal tie rules. First look for an affine 3-flat in supp ĥ. Its threefold product is a 9-flat in supp F̂, forcing degree ≥9 in every basis because projection onto nine pivot coordinates is surjective. Only for survivors, search for invertible binary maps sending every supported mask to weight ≤7, then evaluate the singleton sum in that same basis.",
    "progress_signal": "Return either a matrix and truth table with L²>d, or explicit flat witnesses ruling out whole tie rules under every XOR recoding. The first screen needs only 64-point Walsh transforms, not enumeration of 18-dimensional bases."
  }
]
