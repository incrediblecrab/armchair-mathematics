REPORT:

**No counterexample exists in this two-parameter family.** For every positive rational \(a,b\) and every admissible blow-up factor \(h\), the graph satisfies (3) strictly. Its clique number is exactly \(3\): cells \(0,5,10\) form a triangle, while four clique cells would require four cyclic gaps of at least \(4\) on a cycle of length \(15\).

The exact certificate comes from deleting cells \(I=\{1,2,3\}\). Before scaling, the total vertex weight \(N\), edge weight \(M\), and edge weight \(E\) incident to \(I\) are
\[
N=a+2b+46,\qquad M=2ab+34a+b^2+34b+475,\qquad E=7b+193.
\]
After deletion, the remaining cells split into three independent arcs: \(4\!:\!7\), \(8\!:\!11\), and \(12,13,14,0\). By Ando–Lin, this induced graph has negative squared eigenvalue sum at least \(2h^2(M-E)/3\). Interlacing gives the same lower bound for \(s^-(G)\). Since \(s^+(G)+s^-(G)=2h^2M\) and \(n=hN\), exact expansion gives
\[
4n^2-9s^+(G)
\;\ge\;h^2(4N^2-12M-6E)
=\;h^2\bigl[4(a-b-5)^2+246b+1506\bigr]>0.
\]

Exact root isolation independently checked all 324 of the 581 tested profiles that passed both filters. Writing \(R=9s^+/(4n^2)\), the sample \((a,b,h)=(65,127/2,2)\) had \(n=476\), \(m=68525\), seven simple positive eigenvalues, and \(865739<10^6R<865740\). The largest \(R\) among the 324 occurred at \(a=b=65536\), with \(999816962<10^9R<999816963\).

The approach to equality is real: along \(a=b=t\), cells \(0,5,10\) induce \(K_{ht,ht,ht}\), so \((3t/(3t+46))^2\le R<1\). Thus \(R\to1\) from below, but no parameter crosses \(1\). This settles the proposed profile, not the general conjecture.
