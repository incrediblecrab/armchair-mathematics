REPORT:

The counterexample hypothesis is ruled out for \((c,r,k)=(5,4,2)\). Every 8-regular orientation of \(K_{4,4,4,4,4}\) contains two internally disjoint paths \(a\to b\) and \(b\to a\), where \(a,b\) lie in one class and each path visits each other class exactly once. Their concatenation is a simple 2-balanced cycle. This does not settle Conjecture 1.2 for other parameters.

The SAT instance encoded all 160 edge orientations, outdegree 8 at each vertex, 368,640 path implications, and 622,080 prohibitions on disjoint opposite-direction paths. It was **UNSAT**, without any cycle-blocking clause. An independent reverse-unit-propagation check reached a root contradiction after 65,142 verified clause additions.

The symmetry reduction loses no orientations: each vertex is a source in at most \(2^4=16\) transversals, by AM–GM on its four outneighbor counts, and likewise for sinks. Thus at least \(4^5-2(20)(16)=384\) transversals have neither a source nor a sink and hence contain a directed 5-cycle. Simultaneously shifting the vertex labels modulo four in every class partitions the transversals into 256 groups of four pairwise disjoint transversals. Some group therefore supplies two disjoint directed 5-cycles, which can be fixed up to relabeling.

As a control, exact subset DP counted **1,724,078** directed 2-balanced cycles up to rotation in one regular orientation before the path filter. All 7,776 two-per-class selections contained a cycle; no orientation survived the filter.
