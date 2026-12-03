REPORT:
**No counterexample exists in the three tested tuples.** The exhaustive search covered 10,107 high–high forest types up to row and column relabeling. It allowed every all-high witness shore, not just intervals, and did not require the twin-column plant.

| \((r,s,p,\ell,h)\) | Forest types | Passed individual-edge screen | Admitted joint witnesses |
|---|---:|---:|---:|
| \((7,8,0,3,11)\) | 2,760 | 29 | 0 |
| \((7,8,0,3,12)\) | 4,385 | 8 | 0 |
| \((6,9,0,3,12)\) | 2,962 | 32 | 0 |

The shore search is exhaustive for these tuples. In \(B=I+A\), a heavy arc needs a sole-entry rectangle \(U\times W\) with \(|U|+|W|=13\). If both shores contain low copies, applying 3-connectivity expansion to their two low subsets gives \(|U|+|W|\le 15-6+3=12\): none of the three low–low entries can meet both selected subsets. Thus at least one shore is all-high. Requiring **one common pair of mixed blocks** for all heavy arcs returned UNSAT on all \(29+8+32=69\) surviving forests, with no timeouts.

A separate solver-free count reached the same exclusion. Component zero budgets eliminated 4,865 forests, and 5,226 more lacked an individual witness for some edge. Of the last 16, fifteen required more than ten distinct zeros at one high endpoint, impossible in a length-15 row or column with at least five entries. The final forest required at least \(11\cdot11-2(7\cdot8-11)=31\) opposite low copies across its witnesses; its shore options supplied at most 30.

No matrix reached contraction, so there is no candidate adjacency or deletion certificate. These three tuples are ruled out; the general \(k\ge3\) question is not.
