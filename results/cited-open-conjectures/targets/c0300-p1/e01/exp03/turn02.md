REPORT:
The heavy-edge hypothesis fails for every even \(t\ge4\), for both subdivisions. In every case \(B_u=\alpha\): some maximum independent set contains \(u_0\), so the edge \(u_0v_0\) never has both endpoints excluded from all maximum sets.

The exact triples \((\alpha,B_u,B_v)\) are below. For \(t=t_0+6k\), add \(20k\) to each entry.

| \(t_0\) | \(d=1\) | \(d=4\) |
|---:|---:|---:|
| 4 | \((14,14,13)\) | \((15,15,15)\) |
| 6 | \((20,20,20)\) | \((22,22,22)\) |
| 8 | \((27,27,27)\) | \((28,28,28)\) |

The recurrence is exact, not extrapolated. Enumerating the independent subsets of each tile gave the entrywise max-plus identity \(P^4=P+20\) for the ordinary two-tile matrix. Each rooted or unrooted computation uses one exceptional pair followed by \(P^{t/2-1}\), so adding six tiles raises all three optima by exactly 20. The bulk coefficient is therefore \(10/3>3\).

For the proposed unit boost on both endpoints, the total weight is \(W=8t+d+2\) and the maximum independent-set weight is \(A=\alpha+1\): a maximum set containing \(u_0\) earns the bonus, and adjacency prevents earning it twice. The largest \(3W-8A\) is \(-14\), at \((t,d)=(4,4)\), whereas a counterexample requires a positive value. This rules out the proposed certificate, not the fractional conjecture.
