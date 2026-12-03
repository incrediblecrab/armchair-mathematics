{
  "action": "deepen",
  "reason": "The log gives no unrestricted result for n=8. An index-two split handles this power of two without assuming a CRT decomposition, and the initial search has only 28,048,800 nine-point subsets before symmetry pruning.",
  "hypothesis": {
    "idea": "Search for a 17-point avoiding set in C₈² by fixing its intersection P with H={(x,y): y is even} and testing which points outside H can coexist.",
    "why": "One parity class contains at least nine points. Translation moves it to H without changing any eight-point sum. Every eight-point zero sum uses an even number of outside points; in particular, an outside pair b,c is forbidden exactly when −b−c is a sum of six distinct points of P.",
    "compute": "Enumerate all nine-point subsets of H with no eight-point zero sum, then grow them within H through size 17, deduplicating. For each resulting P, join outside points b,c when −b−c is absent from Σ₆(P). Search for a clique Q of size 17−|P|, pruning whenever Σⱼ(Q) intersects −Σ₈₋ⱼ(P) for j=4,6,8. These tests cover every possible outside count. For any survivor, output its 17 coordinates and independently compute the exact count D₈(0) by descending-cardinality subset DP. If none survives, record the root-orbit sizes and completion counts by |P| so coverage can be checked."
  }
}
