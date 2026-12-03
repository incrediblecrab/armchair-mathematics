REPORT:

**The exact minimum is eight \((4,4)\) vertices.** The proposed 17-vertex family contains no counterexample at \(k=4\). It improves the four-cycle control from nine to eight, but cannot reach zero.

Two independent SAT encodings excluded cost at most seven. The second used all 50 labeled block bits without symmetry restrictions. It enumerated all **11,139,760** ordered partitions \((L,S,R)\) with \(|S|=3\) and both sides nonempty, recording whether a block contributed exactly **one individual arc** from \(L\) to \(R\). Only the 18 ordered singleton-to-singleton blocks survived as possible heavy blocks; none incident to a larger bag did.

**An optimizer:** Number the bags \(0,\ldots,9\), with sizes \((1,1,1,2,3\mid1,1,1,2,4)\). In bag order, their outgoing neighbor lists are
```
[7,9] [6,7,9] [5,6,8] [7,9] [5,6,8] | [0,1,2,3] [0,2,3] [1,4] [0,2,3] [1,4]
```
Each listed block is complete; all others are empty. The expanded digraph remained strong for **all 834 vertex-deletion sets** of size at most three. Exactly bags \(2,7,8,9\) have degree pair \((4,4)\), accounting for \(1+1+2+4=8\) vertices.

All **74 arcs** are individually critical. For 72, delete the other three out-neighbors of the tail or the other three in-neighbors of the head. For the heavy arc \(1\to6\) (bag labels), delete bag \(4\): after removing the arc, the tail reaches only bags \(\{1,7,9\}\). For \(5\to1\), delete bags \(0,3\): the tail then reaches only \(\{2,5,6,8\}\). Both separators have exactly three vertices and exclude the head from reachability.

This rules out the weighted family, not the higher-\(k\) analogue in general.
