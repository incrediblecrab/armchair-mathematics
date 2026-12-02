REPORT:

**No counterexample exists in the tested ring family.** Every ring of at least two lobes from the diameter-at-least-four cubic bases through order 16 is \((1,1,2,3)\)-packing colourable. This also holds when those lobes are mixed with lobes from the nine earlier bases, in any order or orientation, with repetitions. The hypothesis is ruled out in this range; the general question is not settled.

| Base order | Eligible bases | Oriented nonbridge deletions up to symmetry | Contain none of the 22 old transfers |
|---:|---:|---:|---:|
| 10 | 3 | 25 | 16 |
| 12 | 51 | 811 | 416 |
| 14 | 475 | 11,892 | 2,872 |
| 16 | 4,046 | 143,867 | 17,386 |
| **Total** | **4,575** | **156,595** | **20,690** |

The 20,690 surviving deletions gave 6,048 distinct transfers. Combining old and new transfers left **478 inclusion-minimal generators**, each independently verified by SAT. The port profiles use distances capped at each colour’s radius. For rings of length at least two, seam compatibility is exact: a path crossing two seams traverses at least two internal edges between them, so its length is at least four.

**The common closing profile disappeared, but every product retained at least four diagonal entries.** The 478 generators gave 3,819 distinct two-factor products, with 166 inclusion-minimal products and no diagonal entry common to all. Including length three left 165 minimal products. Every right extension of each of those 165 by any generator contained one of the 165. Since Boolean multiplication preserves inclusion, this certifies the four-entry lower bound at *every* length of at least two.

The bound is attained. In graph6 order, the 26-vertex ring `YHeA@GUAo??@?@?A_???@_B???o?????D??B??o???a??CO???B??@C_` has exactly four closing profiles at the Petersen lobe’s left port: \((0,1,2,2),(1,0,2,2),(1,1,0,2),(1,1,0,3)\). Its intact-graph colouring `21301021103120320121010010` has minimum same-colour distances **\((2,2,3,5)\)**.

Length one behaved differently: six new oriented deletions had diagonal-free transfers, but all six restored bases had verified colourings. Closing a seam within one lobe can compare a colour-3 vertex **with itself** around a triangle; the packing definition constrains only distinct vertices. None of those flags is a counterexample.
