{
  "action": "team",
  "reason": "Test four-leg spiders first: they admit an exact CPET test that avoids enumerating edge cuts. Search beyond spiders in parallel so that a negative spider result does not narrow either question prematurely.",
  "hypothesis": {
    "idea": "A spider with at most one unit leg could refute 4.6; an odd-order CPET spider, even one with two unit legs, could independently refute 4.9.",
    "why": "For a spider with leg lengths a,b,c,d, a partition is realizable exactly when, after removing one largest part, the remaining parts pack into bins of capacities a,b,c,d. The unused leg prefixes and hub form the central block. Necessity holds because if a largest part is outside the center, its bin can receive the old central part in its place.",
    "compute": "1. Enumerate sorted leg quadruples by increasing order, rejecting candidates first on near-uniform partitions, then checking every integer partition for survivors with at most one unit leg. 2. Independently search odd spiders for a nonnegative coefficient: evaluate the edge-subset power-sum expansion at e_2=1, e_3=u, all other positive-degree e_i=0, modulo u². The coefficient of u is exactly the requested integer. Check full CPET for each hit. 3. Enumerate small nonisomorphic nonspider trees of maximum degree four; generate connected partition types by edge deletion and test both questions. Retain an explicit tree and a reproducible exact certificate for every hit."
  }
}
