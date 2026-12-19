[
  {
    "idea": "Three agents, ten items: a fixed shuffle of two streams may force the goods deficit and the chores deficit to peak at the same prefix.",
    "why": "The two deficits add, but the available repair is the larger of the two repairs, not their sum. Changing the shuffle changes which deficits coincide without changing either stream’s valuations.",
    "compute": "Use five goods and five chores. Give row 1 goods values (2,5,3,6,4) and chore costs (5,3,4,2,5). In rows 2 and 3 independently swap one adjacent pair in each stream: 256 templates. For each template, index a bitset by all 3^10 pairs of stream assignments. At grid point (j,k), retain pairs satisfying D_goods+D_chores ≤ 3 max(R_goods,R_chores) for every row after j goods and k chores, using signed deficits. Intersect bitsets along each of the 252 monotone paths. Do not prefilter assignments by fairness in either stream alone.",
    "progress_signal": "The minimum final popcount identifies the hardest fixed shuffle; zero certifies its explicit interleaving. Conversely, one assignment pair passing all 36 grid points excludes every shuffle of that template. Absence of such a pair is not a counterexample."
  },
  {
    "idea": "Four agents: three copies of one chore may exhaust the recipients’ combined capacity even when the first two copies can be placed fairly.",
    "why": "This tests a cumulative shortage rather than a single-item trap. Different prefix histories can run out of capacity at different copies, but the chore-cost vector must be the same for all histories.",
    "compute": "Start with 32 seeded eight-item prefixes of signs ++-+--++ and magnitudes in {1,2,4,5}. Enumerate their fair (D,R) states and try every fixed cost vector b in {1,…,6}^4. After j identical chores, row i can own at most U_i(j)=floor((4 max(R_i,b_i)−D_i+j b_i)/(4 b_i)) copies. A state extends through k copies exactly when Σ_i U_i(j) ≥ j for every j=1,…,k: the capacities are nondecreasing, so an unused slot at each step suffices. Skip any prefix with a fair state having three D_i ≤ 0; those three agents can take one copy each for any b.",
    "progress_signal": "Count extendible prefix states after one, two, and three copies for each b. A positive count after two and zero after three gives an eleven-item candidate; the prefix matrix, b, and the failed capacity check for each distinct fair state form an exact certificate."
  },
  {
    "idea": "Five agents: three identical unit-valued rows may impose a shared limit that two heterogeneous agents cannot respect at successive prefixes.",
    "why": "Use signs ----+++++--++-+. The three unit rows cannot absorb all four initial chores. Later, whenever the total signed unit count returns to 1, the two heterogeneous agents together may own at most one more good than chore. Their individual weighted requirements can conflict with that limit.",
    "compute": "Test 64 seeded pairs of heterogeneous rows with magnitudes in {2,3,5,7}. Let T be the total signed unit count and V the signed count assigned to the three unit rows. Their exact joint condition is V ≥ 3(ceil(T/5)−1) at every prefix: goods to a least-loaded unit row and chores to a most-loaded one keep their totals within one. A unit row with no eligible repair already meets its target. Thus branch only three ways per item: either named agent or the unit group. Track V and both named agents’ exact owned utilities and repairs.",
    "progress_signal": "Among histories fair to both named agents, maximize the minimum prefix reserve V−3(ceil(T/5)−1). Zero means a tight but fair allocation; a negative optimum proves failure. For a hit, retain the matrix and independently certify that the full mask is unreachable using all five original row menus."
  }
]
