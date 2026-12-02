{
  "action": "team",
  "reason": "Two searches cover every remaining profile at (k,n)=(3,14); a third covers the sole remaining profile at (4,15). A verified example would disprove the higher-k analogue, not the quoted k=2 theorem.",
  "hypothesis": {
    "idea": "Test three branches without imposing reversal symmetry on the digraph: (1) k=3, h=10, x=y=7 with a three-edge interface matching; (2) k=3, h=11 with (x,y,t)=(7,7,3),(7,7,4),(6,8,3) up to reversal; (3) k=4, h=12 with (x,y,t)=(7,8,4) up to reversal.",
    "why": "The excess above k+1 sums to h−x−t for indegrees in X and h−y−t for outdegrees in Y. Each sum is at most two in these branches. Enumerating its allocations fixes the internal degree margins without guessing internal arcs.",
    "compute": "Enumerate colored heavy forests including isolates, interfaces with matching number at least k, and excess allocations up to joint relabeling. Reject an orbit if any heavy arc lacks a sole-crossing cut compatible with both internal degree matrices. For survivors, require all witnesses in one adjacency, then test strong connectivity after every deletion of fewer than k vertices. Return any candidate as an arc list with degree pairs, deletion-check results and one cut per heavy arc. For exclusions, retain orbit coverage and replayable refutations."
  }
}
