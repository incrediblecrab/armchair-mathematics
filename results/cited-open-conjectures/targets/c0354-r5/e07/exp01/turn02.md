REPORT:

**The doubled-\(K_4\) hypothesis is ruled out in the specified symmetry class.** At \((14,2,2)\), the exact maximum among invariant families containing all four seeds is **1,367**, attained by exactly two orbit lists. That is **679 sets below** the best product, \(22\cdot93=2,046\) on the \(6+8\) split. This does not exclude nonsymmetric families containing the same seeds.

**Upper certificate.** Of 264 orbits, 74 passed the self-pair test and 51 of those were compatible with the seed. Their total weight was 3,398, but there were 578 conflicting orbit pairs. Both the minimum intersection and the minimum common omission for every orbit pair were independently checked on 14-bit masks, fixing one representative of the first orbit and ranging over the entire second orbit.

After forcing the seed orbit (weight 4), the remaining 50 vertices had exact maximum compatible weight 1,363. The integer recurrence was
\[
D(S)=\max\{D(S\setminus\{v\}),\;w_v+D(S\setminus(\{v\}\cup N(v)))\},
\]
where \(N(v)\) is the conflict neighborhood and \(D(\varnothing)=0\). Splitting disconnected components additively and branching on greatest remaining conflict degree, then greatest weight, then least ID, took 413 memoized states.

**Attaining family.** Order edges as \(01,02,03,12,13,23\). Represent each ternary occupancy profile by its lexicographically least vertex relabeling, and index the 66 representatives lexicographically from zero. Orbit ID is \(4i+\mathbf1_a+2\mathbf1_b\). Take every mask in these orbits, including all independent swaps of edge copies:

`100, 101, 102, 112, 132, 160, 168, 176, 180, 188, 192, 196, 200, 208, 212, 224, 228, 236, 240, 244, 252`

Orbit `101` contains the four seeds. Direct expansion gave exactly 1,367 distinct sets, with minimum pairwise intersection **2** and minimum common omissions **2**.
