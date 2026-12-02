REPORT:

No counterexample was found. Odd closure can raise \(\chi_f\), but the largest exact odd-ring value was \(8/3\), not greater. **For any fixed four-port patch whose two-copy ring satisfies the bound, period three is the only odd period that needs testing.**

To see why, fix nonnegative patch weights \(w\) and put \(t=3\sum_v w(v)/8\). The transfer graph has four states: the four possible masks on the preceding right-port pair. Call a closed walk *good* if its weight is at least \(t\) times its length. Suppose good walks of lengths two and three exist. A good loop can be repeated at every length. Otherwise the good two-walk uses two distinct states. If the good three-walk uses three distinct states, it must meet the two-walk, so they can be concatenated. If it uses only two states, deleting its below-threshold loop leaves a good two-walk on those same states. Either way, there is a good walk of every odd length \(3+2j\). This argument applies separately to every \(w\); it does not require the two fractional colorings to agree at a seam. Since rotation averaging preserves any strict separating witness, a violation at any odd period with period two feasible implies a violation at period three.

**Exact computations:**

| Four-port patch search | Result |
|---|---|
| 352 presentations, periods \(2,3,5,7,9,11\) | Rational coloring laws and integer-weight closed-walk optima agreed in all 2,112 cases. At each odd period, 34 attained \(8/3\); none exceeded it. |
| Hamiltonian cycle plus a matching saturating precisely the nonports, even patch orders 6–18 | All 10,982 enumerated disk presentations had all-period certificates: 10,944 at \(5/2\) and the remaining 38 at \(8/3\). These are upper bounds, not asserted optima. |
| 1,559 sampled presentations where closing one copy creates a triangle | All admitted exact \(8/3\) colorings for every period \(k\ge2\), despite the obstruction to repeating a single patch coloring. |
| 101 presentations selected from difficult seeds and their expansions, orders 16–28 | Every period-two and period-three optimum was exact and at most \(13/5\). The four-state argument therefore bounds **every** period by \(13/5\) for these patches. |

The parity effect was genuine even above \(5/2\): take \(C_{16}\) in numerical order, add chords \(2\!-\!14,3\!-\!12,5\!-\!11,7\!-\!10,8\!-\!15,9\!-\!13\), and join \(0_i\) to \(1_{i+1}\) and \(6_i\) to \(4_{i+1}\). The exact values were \(5/2\) at period two, \(48/19\) at period three, and \(5/2\) at periods \(5,7,9,11\). At period three, unit weights gave \(W=48,\ A=19\): \(8A-3W=8\), on the nonviolating side.

**Rebuildable equality certificate.** Take patch edges \(02,03,12,13\) and paths \(0-4-5-1,\ 2-6-7-3,\ 4-8-9-10-11-5\). Join \(11_i\) to \(8_{i+1}\) and \(10_i\) to \(9_{i+1}\), cyclically. Give vertices \(0,\ldots,7\) unit weight and the rest zero in each copy. Those eight vertices have independence number three, and \(\{0,1,6\}\) can be taken in every copy, so \(A=3k,\ W=8k\) exactly. Conversely, choose uniformly from the eight patch masks `609, 616, 1411, 1411, 1444, 2588, 2588, 2642` and repeat the chosen mask in every copy (bit \(v\) denotes vertex \(v\)). Every row respects both joins and every vertex occurs at least three times. Thus \(\chi_f=8/3\) for every \(k\ge2\).

The longer-odd-period mechanism is ruled out once periods two and three pass. An untested patch could still fail at period three, but the computations support the conjectured extension rather than contradicting it.
