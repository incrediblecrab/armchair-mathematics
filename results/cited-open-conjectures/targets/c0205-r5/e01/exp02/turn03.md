REPORT:
**No counterexample in the three requested parameter pairs.** Among 3,944,908 strongly \(k\)-connected candidates, **none had even one critical heavy arc orbit**. Minimality requires all three.

| \((k,m)\) | Normalized candidates | Not strongly \(k\)-connected | Strongly \(k\)-connected, by number of critical heavy orbits \((0,1,2,3)\) |
|---|---:|---:|---:|
| \((3,3)\) | 18,252 | 0 | \((18{,}252,0,0,0)\) |
| \((3,4)\) | 1,127,844 | 159,588 | \((968{,}256,0,0,0)\) |
| \((4,4)\) | 2,958,400 | 0 | \((2{,}958{,}400,0,0,0)\) |

I fixed the three zero-shift matchings \(Y_0\to X_0,\ Y_0\to X_1,\ Y_1\to X_0\), then enumerated every forward endpoint pair, forward shift, and loopless internal shift set satisfying the degree equations. The counts are normalized descriptions, not isomorphism classes.

The exact test used partitions \(V=P\sqcup S\sqcup Q\) of the **lift**, with \(P,Q\ne\varnothing\) and \(|S|=k-1\). No arc from \(P\) to \(Q\) certifies failure of strong \(k\)-connectivity; for a strongly \(k\)-connected candidate, a heavy representative \(e\) is critical exactly when it is the **sole** arc from \(P\) to \(Q\) for some partition. An independent vertex-deletion and reachability check agreed on every \((3,3)\) candidate and on 512 sampled candidates at each larger pair. It also accepted all three directed cycle-power controls as minimal and correctly found every vertex to be \((k,k)\).

The hypothesis is **ruled out at these parameters**: the obstruction was heavy-arc minimality, not a shortage of strongly connected candidates. This does not settle other parameters or the general \(k\ge3\) question.
