REPORT:
Every connected graph in the proposed planting with **four or six pentagons** admits a proper 2-homogeneous colouring with at most four colours. The search was exhaustive for both parameters.

| Pentagons | Labelled matchings | Connected matchings | Connected matchings certified | Four-colour witnesses used up to symmetry |
|---:|---:|---:|---:|---:|
| 4 | 16,812 | 16,800 | 16,800 | 44 |
| 6 | 1,804,313,400 | 1,803,809,280 | 1,803,809,280 | 1,070 |

The forward/backward choices at each position gave 44 and 560 orientation classes, respectively, up to permuting pentagons and applying a common rotation or reflection. For each witness, the computation checked properness on every cycle edge. It then accepted a matching edge \(uv\) only if its endpoints had different colours and, **at each endpoint**, the matched neighbour and the two cycle neighbours displayed exactly two colours. Thus one witness certified every matching made entirely of its accepted edges. After blocking those matchings, the generator exhausted every class; an independent bitset count confirmed zero connected matchings remained uncovered.

This rules out the hypothesis at both tested sizes, not just on a sample. It does not settle larger pentagon factors or Question 4.1 in general.
