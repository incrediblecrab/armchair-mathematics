{
  "action": "deepen",
  "reason": "Both remaining order-14 cases admit the same exact search: because every heavy-edge witness has an all-high side, its existence can be tested using just one mixed block. The two blocks need only be paired if their witness sets together cover all 11 heavy edges.",
  "hypothesis": {
    "idea": "Test whether any pair of mixed blocks covers all heavy edges for either (r,s)=(7,7) or (6,8), with p=0, ℓ=3 and h=11.",
    "why": "For a set U of high rows, let c(U) count its low-column neighbors. In a valid matrix, U witnesses xy exactly when x is the unique neighbor of y in U and |N_F(U)|+c(U)=|U|+3: take W to be y together with all columns outside N(U). The transpose handles all-high column witnesses. A mixed-block perfect matching gives c(U)≥|U|, so only sets with |N_F(U)|≤3 need testing.",
    "compute": "For each surviving degree-marked forest, enumerate each mixed block up to permutation of its low endpoints: their supports form a multiset of three triples and otherwise quadruples, with incidence totals fixed by the marked degrees. Require a perfect matching. Record an 11-bit witness mask per block and reject forest cases with no pair of masks whose OR covers all edges. For every covering pair, retain all realizing blocks and try the six bijections joining their three degree-3 endpoints into the low-low matching. Contract compatible mixed matchings and check degrees, all 106 vertex-deletion sets, and a sole-arc cut for every arc. Report exact exclusion counts or the certified digraph."
  }
}
