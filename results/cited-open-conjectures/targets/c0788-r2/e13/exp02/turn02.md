REPORT:

**No counterexample. The split-fibre family is ruled out for every \(m\), regardless of the run starts.** This supports the conjecture but does not settle it for arbitrary sets.

Let \(H\) count the admissible occupancies on the nine-vector list. The exact coefficient computation tested all **911,016** labelled \((s,a,b,c)\) at \(m=3,\ldots,16,18,20,22,24\). None had \(B=H\). The minimum \(B-H\) was 5 at \(m=3\), 8 at \(m=4\), 10 at every tested odd \(m\ge5\), and 11 at every tested even \(m\ge6\). These count **occupancies**, not point subsets.

The strict inequality \(B>H\) holds at untested orders too. Pair points within the four \((x\bmod2,y\bmod2)\) classes. At most three points remain unpaired, so there are at least \(2m-1\) pairs. Their quotient sums lie in \(2Q\cong C_m\); Erdős–Ginzburg–Ziv gives \(m\) pairs summing to zero there. This yields an admissible occupancy. For odd \(m\), every listed vector has odd counts in two distinct parity classes, so this occupancy is unlisted.

For even \(m\), suppose every admissible occupancy is listed. Delete one point from the first full fibre and one from short run \(j\), for either \(j=4\) or \(5\). The parity-class sizes are now \(m-1,m,m,m\), still giving \(2m-1\) pairs and hence an admissible occupancy. It must use **all \(m\) remaining short-run points** and one full fibre: the only listed admissible pair of full fibres was the first and second, and the first is no longer full. Thus the remaining short-run height sum \(Y_j\) must be \(0\) or \(m\) modulo \(2m\). Since \(Y_4-Y_5=2(c-b)\ne0\bmod 2m\), this forces \(c-b=m/2\bmod m\).

Now put \(t=m/2\) and take occupancy \((t,t,t,t-e,e)\). The feasible values of \(e\) include consecutive integers, since the two short runs are nonempty and have total capacity \(2t+1\). Horizontal parity cancels, and the height sum is
\[
m(a+b+1)+2(c-b)e\equiv m(a+b+1+e)\pmod{2m}.
\]
Choosing the parity of \(e\) makes this zero. This occupancy is unlisted, a contradiction.

Every unlisted occupancy partially uses a full fibre, so its width is at least \(m-1\). Its distinct-index sums therefore cover every residue modulo \(m\), guaranteeing an actual zero-sum \(2m\)-subset for **every** choice of starts.
