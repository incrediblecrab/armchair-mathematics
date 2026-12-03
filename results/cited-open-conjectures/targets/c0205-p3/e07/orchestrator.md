{
  "action": "team",
  "reason": "At n=14, k=5 is excluded without enumeration. The two heavy trees have at least four leaves, but only 14·7−12·8=2 unused zero slots in total. Some leaf therefore uses all seven of its zeros in its sole witness. For a row leaf, the witness needs one other row avoiding those seven columns and the heavy head. That row must have ones in all six remaining columns, which are tight. It is thus a tight row contributing six tight–tight entries, contradicting q=5. The column case is the transpose. This leaves three distinct order-14 searches.",
  "hypothesis": {
    "idea": "Test (k,p)=(4,0),(3,0),(3,1) in parallel. Generate weighted heavy trees before filling matrix blocks: the weights determine both side sizes of every heavy-arc witness.",
    "why": "Give each slack line v weight w(v) equal to its excess over line sum k+1 plus its unused zero slots. For a heavy edge uv, the zeros its witness uses at u equal the total weight on the v side of the tree cut T−uv: summing zero budgets on that side counts μ=n−k−1 slots per internal edge. Thus each tree weighs exactly μ. At a row leaf with excess a and b unused zeros, the witness needs a+b other rows, all supported on the leaf's neighbors other than the heavy head plus at most b further columns. This prunes trees before a matching search.",
    "compute": "Enumerate weighted forests up to bipartition-preserving isomorphism, apply the leaf constraint and its transpose, then complete surviving matrices and test diagonal matchings. For p=1 retain the distinguished slack–slack matched entry when computing supports. For any survivor output adjacency masks, exact degree pairs, intact deletion checks, and one blocker per arc; for exclusions retain reproducible pruning counts."
  }
}
