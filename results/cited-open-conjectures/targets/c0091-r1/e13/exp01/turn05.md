REPORT:

**No counterexample exists in the proposed family.** After the core feasibility screen, the exhaustive search covered **55,995,753** connected join constructions. Exactly **55,985,737** admitted a proper 2-homogeneous four-colouring. The other **10,016** admitted no proper 2-homogeneous colouring with any number of colours.

| Edges from unmarked vertices to marks | Join constructions | Four-colourable | Unrestricted-impossible |
|---:|---:|---:|---:|
| 2 | 172 | 172 | 0 |
| 4 | 29,524 | 29,524 | 0 |
| 6 | 1,303,299 | 1,303,257 | 42 |
| 8 | 11,140,808 | 11,137,304 | 3,504 |
| 10 | 43,521,950 | 43,515,480 | 6,470 |

The search covered all Tutte barrier patterns by enumerating the unmarked core directly. Of all **36,327** nonisomorphic simple subcubic graphs on 12 vertices, **9,390** lacked a perfect matching, had total degree deficit at most ten, and had a free incidence in every component. Forty were already unrestricted-impossible using only core edges and neighbourhoods of core-degree-three vertices. For the other **9,350**, the search enumerated every compatible graph on the five marks up to symmetries of \(S\), then every simple attachment filling the deficits. The table counts constructions, not isomorphism classes.

The unrestricted test branched on which two neighbours of each vertex were equal, enforcing inequality with the third neighbour and across every edge. Thus a four-colour failure was not mistaken for a counterexample. Four-colour witnesses were checked against the exact open-neighbourhood condition and reused only when they remained valid at every changed endpoint.

**The hypothesis is ruled out.** Together with the earlier perfect-matching search, this excludes every prescribed join of this \(S\) to a 17-vertex five-mark shore: when the unmarked vertices have a perfect matching, deleting it leaves exactly the previously tested disjoint union of cycles. The general question remains open.
