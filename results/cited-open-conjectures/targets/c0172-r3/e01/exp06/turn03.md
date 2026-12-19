REPORT:
**The `OOOIIIOIOI` sleeve family cannot give a counterexample.** Every finite word of inner-rim rotations admits a valid 4-coloring, for every choice of guarded inner-edge triangles in each sleeve. This rules out the hypothesis, not counterexamples among other near-triangulations.

The exact computation required every guard-eligible triangle to be rainbow but counted **no guard colors** toward its corners’ neighbor requirements. Thus one certificate covers all guard subsets: any inserted degree-three guard sees three colors, and adding it cannot spoil a corner already seeing three.

Starting with a three-colored pentagonal rim and the fourth color on the hub, I tracked rim colors up to color permutation and the colors already seen by each rim vertex. Masks of size at least three were marked satisfied. A transition checked all five retiring vertices against their old masks plus their new neighbors. Starting the walk at inner index \(r\) and outer index zero gave this complete reachable-table graph:

| Table | Rim states | Fully satisfied | Next table for \(r=0,1,2,3,4\) |
|---|---:|---:|---|
| A (cap) | 5 | 0 | B, B, B, B, B |
| B | 27 | 2 | C, D, E, E, F |
| C | 53 | 3 | E, E, E, E, E |
| D | 55 | 3 | E, E, E, E, E |
| E | 65 | 3 | E, E, E, E, E |
| F | 64 | 3 | E, E, E, E, E |

Every positive-depth table contains a fully satisfied state. By depth three, **every** rotation word reaches the same fixed table E, so no longer word can fail. At depth zero, separate enumeration found valid colorings for **32 of 32** cap guard subsets.
