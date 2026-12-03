REPORT:

**No counterexample exists in the \(K_5\) construction when each fragment has at most 16 vertices.** For every choice of five connected simple fragments, each with four distinct degree-two terminals and all other vertices cubic, and for every ordering of their ports, the assembled graph either admits a proper 2-homogeneous four-colouring or admits no such colouring with any palette. This rules out the hypothesis in the tested range, not Question 4.1 in general.

| Fragment order | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fragment types | 1 | 4 | 25 | 198 | 1,892 | 21,434 | 280,855 |
| Infeasible even with unrestricted colours | 0 | 0 | 0 | 0 | 3 | 27 | 264 |
| Admit the monochromatic-terminal five-colour planting | 0 | 0 | 3 | 28 | 517 | 7,760 | 129,620 |

**Exact certificate.** Each four-colour boundary table records the colours at both ends of all four joining edges, up to palette permutation: 868 possible patterns. At a terminal of colour \(x\) with internal neighbour colours \(a,b\), the exterior colour must belong to \(\{a,b\}\) if \(a\ne b\), and must lie outside \(\{x,a\}\) if \(a=b\). Thus matching the two ends of each edge in reverse order is both necessary and sufficient for gluing. The 294 fragments with empty four-colour tables also failed exhaustive palette-normalized search allowing one fresh colour at each vertex.

For the other 304,115 fragments, every ordered table contains one of **7,116 inclusion-minimal tables**, independently recomputed from the graph constraints by SAT. The exact \(K_5\) boundary search certified all
\[
7{,}116^5=18{,}246{,}505{,}277{,}281{,}176{,}576
\]
ordered minimal-table tuples. It grouped tables by shared patterns, joined three sites, and checked that the resulting relation always accepted a pair of patterns from the remaining two tables. The 66,393 successful groups covered all \(7{,}116^3=360{,}336{,}136{,}896\) ordered first-three choices, each against **every** last-two choice. Containment then covers all \((24\cdot304{,}115)^5\) labelled fragment-and-port choices, without assuming a five-colour witness.

**A near miss explains why the planting is not enough.** There is a 54-vertex example in which five colours allow all five sites to have monochromatic terminals, but four colours require **at least two sites to split**. To rebuild it, use fragments \(A,B,C,C,C\) at sites \(0,\ldots,4\). Take the union of the listed cycles and paths; the last column assigns terminals to the other sites in increasing site order.

| Fragment | Cycles | Additional paths | Terminals in neighbour order |
|---|---|---|---|
| \(A\) | \((0,1,8),(3,9,5,10),(6,7,11)\) | \(0-6,\ 1-2-3,\ 2-4-5,\ 4-7\) | \(11,8,10,9\) |
| \(B\) | \((0,1,6),(0,1,8,2,9,4),(3,5,7,10)\) | \(2-3,\ 4-11-5,\ 6-7\) | \(10,8,9,11\) |
| \(C\) | \((0,6,1,7),(3,8,5,9)\) | \(0-4-2-1,\ 2-3,\ 4-5\) | \(9,8,7,6\) |

Checked colourings, in site order and then local vertex order:

```text
5 colours: 232130324444 344344232222 1012043333 3030401111 3131210000
4 colours: 010212103333 122122010000 3203201111 1301312230 1212023310
```

If four sites remain monochromatic, their colours must be distinct because they induce a \(K_4\) on the joining edges. After fixing those colours, there are exactly \(5\cdot3^4=405\) possible boundary assignments with one split site. None extends in this example. The displayed four-colouring splits exactly two, so the obstruction is to **repairing the planting at one site**, not to four-colourability.

The exclusion also persists under arbitrarily many ordinary rung extensions and terminal decorations by individually four-feasible two-terminal fragments of order at most 12: all 35,580 minimal-table extension checks retained a certified minimal table. Larger fragments outside these extensions remain unexcluded; no candidate requiring a fifth colour survived.
