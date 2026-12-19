REPORT:
**The proposed \(k=3,n=14\) family is ruled out.** In every strongly 3-connected completion, all ten \(B\to A\) arcs are individually removable. Exactly 39 of the 49 arcs are critical, rather than the 49 required for minimality.

The 32 forest-feasible priority pairs, across all 192 port matchings, gave **1,348,664** completions. Every one was strongly 3-connected; none had even one heavy arc with a sole-exit witness of **any** side size. The full degree-three-capped census gave **255,214,154,699** strongly 3-connected completions, of which **226,064,747,510** passed the heavy-forest test. These counts use ordered pairs of half-orbit representatives and all six port bijections, not isomorphism classes of completed digraphs.

**The obstruction also holds without the cap or forest assumption.** Suppose a heavy arc were the sole exit from \(X\) to \(Y=V\setminus(X\cup S)\), where \(|S|\le2\). If \(X\cap A\ne\varnothing\), it has at least three external out-neighbors by strong 3-connectivity. At most \(|S\cap A|\) of them lie in \(A\), so at least \(3-|S\cap A|\) matching arcs start in \(X\cap A\). Likewise, if \(Y\cap B\ne\varnothing\), at least \(3-|S\cap B|\) matching arcs end there. These two collections must be disjoint: a shared arc would be a second exit. But their sizes sum to at least \(6-|S|>3\), and the matching has only three arcs.

Thus \(X\subseteq B\) or \(Y\subseteq A\). By reversal and exchange of the parts, take \(X\subseteq B\) and write \(x=|X|\). Counting its outgoing arcs gives
\[
4x\le \binom{x}{2}+2x+1,
\]
since the graph is oriented, at most two vertices are deleted, and only one arc exits to \(Y\). Hence \(x\ge5\). Any vertex in \(Y\cap B\) would then have at most \(6-x\) predecessors in \(B\) and one in \(A\), fewer than its required three. So \(Y\subseteq A\). Now every surviving \(B\to A\) arc exits \(X\) into \(Y\). Deleting two vertices covers at most eight of those ten arcs, leaving **at least two**, a contradiction.

This excludes the entire proposed family, not the general \(k\ge3\) analogue.
