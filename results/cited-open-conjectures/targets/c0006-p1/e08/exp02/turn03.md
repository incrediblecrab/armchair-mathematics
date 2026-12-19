REPORT:
**No counterexample at \((3,18)\) in the proposed family.** Across all \(515{,}372{,}544\) rotation, marking, and apex-gap choices, the exact minimum longest smaller-endpoint-first blue alternating path is **19**. A counterexample on 43 vertices would require at most 17.

Before marking, 170 of the 289 rotation pairs had longest path 18 and 119 had longest path 19. None could avoid \(\mathrm{AP}_{18}\): the last 17 original vertices form a blue clique, and their largest vertex has an earlier blue neighbour outside it—of type 4 if the largest has type 1, or type 0 if it has type 3. Starting at that neighbour and then traversing the clique largest, smallest, next-largest, and so on gives the required ordered path. Marking and apex insertion preserve it. For the 170 words scoring 18, exhaustive elimination using marked pairs and then 12,130 explicit blue-path certificates showed that **every** completion contains \(\mathrm{AP}_{19}\).

**An order attaining 19:** use the type word \((20)^8\,0\,4^8\,1\,(13)^8\). Mark positions \((4,27,13,36,25)\) for types \((0,1,2,3,4)\), respectively, counting from 1 before insertion. Insert the apex immediately after position 1. Independent interval DP gave longest blue path exactly 19; one traversal in the final ranks is \(1,19,2,18,3,17,\ldots,9,11,10\). Direct counting gave 353 red edges and zero red triangles.

This rules out the specified orders, not other orders of the same graph or Conjecture 4.13 itself.
