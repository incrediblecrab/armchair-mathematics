{
  "action": "deepen",
  "reason": "An exact projection lower bound already exceeds the affine threshold by 3 energy units. Verify this witness and compute its exact potential share.",
  "hypothesis": {
    "idea": "Take N=4, K=3, with tie edges 1→2, 1→3, 1→4 and 2→3→4→2. Use the strictly decreasing, nonaffine payoff f(r) = -16r - 1_{r=0}, with values (-1,-16,-32,-48).",
    "why": "Let u be the payoff flow and take the trial potential φ(s)=16∑ᵢsᵢ. Counting each upward game edge once gives ‖u‖²=213244, ⟨u,δφ⟩=162912 and ‖δφ‖²=165888. Orthogonal projection therefore gives E_pot ≥ 2⟨u,δφ⟩−‖δφ‖² = 159936 > 159933 = (3/4)‖u‖².",
    "compute": "Enumerate the 81 profiles and 324 upward edges using Eq. (5). Check the three integer sums, then form the edge-by-profile incidence matrix D, pin ψ(0,0,0,0)=0, and solve DᵀDψ=Dᵀu over the rationals. Report ‖Dψ‖²/213244 as a reduced fraction."
  }
}
