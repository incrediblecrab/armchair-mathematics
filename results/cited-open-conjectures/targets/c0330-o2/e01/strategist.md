[
  {
    "idea": "Search the one-spare-vertex case n=s+k+1 for k=4,5. A counterexample here would have exactly 7 missing edges for k=4 or exactly 11 for k=5.",
    "why": "Take a counterexample with least s in this slice. It has no universal vertex by Proposition 2.4 and the s=3 theorem. Proposition 2.5 then gives minimum degree at least s+1: at degree s, the entire neighborhood would be an s-clique adjacent to every nonneighbor. Thus F=complement(G) has maximum degree at most k−1. For any edge f of F, a saturation witness omits one vertex x, and F−f−x must fit inside Q=complement(P_k) plus s isolates. Hence |E(F)|≤1+(k−1)+|E(Q)|, giving 7 or 11. Theorem 2.1 requires more than 6 or 10, respectively, to beat the conjecture. Both bounds must therefore be tight.",
    "compute": "Start with Q plus s isolates, add x with exactly k−1 neighbors, then add one missing edge f not incident to x. Only 4≤s≤k+1 is needed: all s isolates must meet x or f because F itself has no isolates. For each generated F, test whether omitting any one vertex leaves a subgraph of Q plus s isolates; repeat after deleting each edge of F.",
    "progress_signal": "A hit fails the embedding test for every omission in F but passes for every edge deletion. Record the omitted vertex and path ordering for each deletion. An empty enumeration rules out this entire slice for both k values and every s≥4."
  },
  {
    "idea": "At (s,k,n)=(4,6,14), look for a degree-6 vertex v whose seven nonneighbors see different 4-cliques in N(v), with no single 4-clique seen by all seven.",
    "why": "This is the first admissible order for P6. The target is 6+40+9=55 edges. Proposition 2.5 requires a common 4-clique for each missing edge vu, but does not require the same clique for different u. Six neighbors give room for that distinction without paying for six universal vertices.",
    "compute": "Fix v at minimum degree 6. Enumerate the 156 unlabeled graphs D on N(v). For each, the only unknowns are 42 cut edges to the seven-vertex remainder U and 21 edges within U. Sort the seven neighborhood masks, require each to contain a 4-clique of D, and cap the total at 54 edges. Prune with 2|E(D)|+z≤26, where z counts cut edges beyond the mandatory 28; this follows by summing degrees in U. Solve one D at a time. Verify survivors by enumerating every 4-clique and testing its common neighborhood for a six-vertex path, before and after each missing-edge addition.",
    "progress_signal": "A certificate is a graph with at most 54 edges, zero successful clique-path tests before addition, and a labeled 4-clique and ordered P6 after every addition. Completed negative runs eliminate specific neighborhood types without claiming to settle other minimum degrees."
  },
  {
    "idea": "For k=5 and larger s, test graphs on two cyclically indexed vertex classes of size t, with t=8,9,10 and s=t−2,t−1,t.",
    "why": "The two classes can have different degrees: one can supply most clique vertices while the other stays sparse. Letting cross-neighborhoods shift cyclically avoids assuming a universal center. The symmetry also makes an exact saturation check inexpensive: every missing edge is a translate of one of at most 2t representatives.",
    "compute": "Choose symmetric nonzero difference sets A,B in Z/t for edges within the two classes, and a set C for cross edges i to i+c. There are at most 2^20 mask triples before quotienting C by rotation. With m=2t−s, keep only graphs with t(|A|+|B|)/2+t|C| strictly below binom(s,2)+sm+ceil((5m−4)/6). Reject any missing-edge representative lacking a common s-clique. Then test all s-cliques for a P5 in their common neighborhood, first in G and then after adding each representative.",
    "progress_signal": "A hit is specified by (t,s,A,B,C), the exact edge count, zero original clique-path hits, and one center and ordered path per missing-edge representative. Translation supplies the witnesses for every other missing edge."
  }
]
