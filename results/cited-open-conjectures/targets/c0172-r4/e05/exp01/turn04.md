REPORT:

**No counterexample exists in the tested family.** Starting from either a marked or an unmarked triangle, the exact search closed on **564,303 reachable profiles**. Every profile contained a single jointly attainable state satisfying all boundary vertices at once, with all interior vertices already satisfied.

| Boundary length | Profiles up to rotation and reflection | Moves per profile | Transitions tested | Last depth with a new profile |
|---|---:|---:|---:|---:|
| 3 | 5,453 | 18 | 98,154 | 30 |
| 4 | 558,850 | 48 | 26,824,800 | 46 |

Depth 47 added no profile, so the **26,922,954 transitions** cover arbitrarily long replacement sequences, not just sequences through depth 46. Some profiles at each boundary length had only one accepting state up to color renaming, but none had zero.

Each state retained the boundary colors and their **open-neighborhood** color sets jointly. Degrees were capped at three; seen sets of size at least three could be merged because later moves only add neighbors. Each retiring vertex was tested after its final neighbors were added. On a marked face, the degree-three center forces distinct corner colors. Giving it the missing fourth color then satisfies all three corners, so this choice loses no witness to existence. No properness condition was imposed on unmarked faces.

The proposed incompatibility is therefore ruled out for this construction, including every allowed choice of fan-face markings. This supports Conjecture 1.4 but does not settle it for other near-triangulations.
