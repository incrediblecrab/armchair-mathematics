{
  "action": "extremes",
  "reason": "Vary k at fixed excess n−2k. A packing bound distinguishes two nearby regimes: at n=2k+4 it can exclude a whole family uniformly in k, while at n=2k+6 a mixed cut has twice the available capacity. The latter is a better counterexample target.",
  "hypothesis": {
    "idea": "Charge each private heavy arc with witness (P,S,Q) to every cell of (P∩X)×(Q∩Y). Each cell can be charged by at most q+p−k distinct heavy arcs.",
    "why": "Fix a∈X and b∈Y and one packing of k internally disjoint a→b paths. Every arc charged to (a,b) belongs to that same packing: one path avoids its separator and must cross its private cut. On each path, the number of X→Y arcs minus the number of heavy arcs is one minus the number of internal gateway vertices. Summing gives the bound. Forward-arc cells cannot be charged at all.",
    "compute": "First test the bound at x=y=k+2, p=0, q=k+1. When the forward arcs form a matching, at most k heavy arcs have pure-shore witnesses. The other k+3 need disjoint rectangles. For k≥4, prove each has area at least k+1: |P∩Y| and |Q∩X| are at most two, and if |P∩X|=1 then |Q∩Y|≥k. Two vertices in P∩Y would then each miss at least k internal successors, impossible since their combined heavy degree is at most k+3 in the spanning tree. Apply the dual for a single column. The required area exceeds (k+2)^2−(k+1). Check repeated forward endpoints separately: exhausting all k+1 forward arcs pins a repeated tail or head to the corresponding packing endpoint. Then target x=y=k+3, p=0, q=k+2 at k=4 and 5, where cells can be charged twice. Search heavy trees and forward sets with this capacity constraint before completing internal arcs; certify any survivor directly by deletion tests and a private cut for every heavy arc."
  }
}
