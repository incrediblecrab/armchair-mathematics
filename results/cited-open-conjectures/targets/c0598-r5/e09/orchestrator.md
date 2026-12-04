{
  "action": "deepen",
  "reason": "Test the smallest possible dominating biclique, |Q|=4. It forces an eight-vertex seed without assuming an outside component: three cops on Q can change which vertex they leave vacant in one turn, forcing the robber to move between private-neighbor classes on demand.",
  "hypothesis": {
    "idea": "No minimal P₆-free counterexample has a dominating biclique on four vertices. Combine the forced private-neighbor seed with a mobile third cop rather than retaining a prescribed biclique edge.",
    "why": "Label Q={q₀,q₁,q₂,q₃}. With only qᵢ vacant, every safe robber sees exactly qᵢ in Q. The cops can transfer the vacancy to any qⱼ by shifting cops simultaneously along a path in Q. Thus a winning robber r₀ for vacancy 0 must have three distinct neighbors r₁,r₂,r₃, each seeing exactly its namesake in Q. Once Q is fixed, only the three edges among r₁,r₂,r₃ are undecided in this seed. There is also a stronger pursuit move: two cops on opposite shores can swap to any new opposite-shore pair in one turn while the third moves independently.",
    "compute": "Enumerate both shore splits (1+3 and 2+2), all within-shore edges, and the eight seed-edge masks up to symmetry. Discard induced P₆s. From each required winning state, branch on replies to vacancy transfers and to moves that relocate both anchors while advancing the third cop. Include every compatible new-vertex reply with a nonempty Q-contact mask; do not treat a depth cutoff as elimination. For any finite candidate, certify zero induced P₆s and nonempty unrestricted three-cop evasion sets for every opening. Exhausting the branches would exclude |Q|=4 only."
  }
}
