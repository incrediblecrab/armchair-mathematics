REPORT:

**No counterexample.** For \(k=2\), the exact minimum boundary drift was \(\delta=0\) for every square-ended subdivided cylinder tested, with the computation covering **arbitrarily many bands**. Every tested cube-mesh block preserved the same boundary law, and every tested cap accepted it. This rules out the proposed obstruction for these families, not for planar graphs in general.

The repeatable law on masks \((\varnothing,0,1,2,3,02,13)\) is
\[
u=v=\tfrac1{10}(0,1,1,1,1,3,3).
\]
Each vertex has coverage \(1/10+3/10=2/5\). The certificate is an equal mixture of two square palette types, \(B=(12,34,15,34)\) and \(C=(12,34,12,35)\), sampling one of the five colors uniformly. Every block admitted either both transitions \(B\to B,\ C\to C\), or both \(B\to C,\ C\to B\). Thus each block transports the mixture exactly, even after a quarter-turn. Some restrictions were genuine: a single band with intact rings and radial path lengths \((1,3,2,3)\) forbids alternating-to-alternating palettes but admits the swap \(B\leftrightarrow C\).

**Cylinder scope.** On \(C_4\times P_t\) with intact end rings, the exact transfer computation used 107 palette orbits and verified 149,739 transitions in a closed induction invariant. It covered all edge replacements of lengths \(1,2,3\) with no resulting 5-cycle. Longer paths are covered too: truncating a length of at least four to three cannot create a 5-cycle, and every pair of endpoint palettes extends along every path of length at least four.

**Mesh and cap scope.** On the \(2\times2\times1\) cuboid surface mesh, all 132 symmetry classes of nonbipartite, odd-girth-at-least-seven decorations with at most nine singly subdivided edges passed. So did all 1,677 symmetry classes of minimal repairs with one or two length-two edges and all other lengths one or three; additional length-three repairs only relax the endpoint constraints. Every intact facial cap admitted **both** \(B,C\), and every disjoint port pair admitted a matching. Hence the full composition with unequal tested caps works for every repetition count: choose a split type at the left cap, transport it through each matching, and relabel colors to glue at each port. The right cap accepts either final type. This gives an actual **\((5:2)\)-coloring** of every such finite chain, not just a stationary fractional profile.
