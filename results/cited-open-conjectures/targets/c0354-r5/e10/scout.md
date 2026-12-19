**The triangle pattern cannot give a counterexample: its exact maximum with all three exceptional fibres larger than 260 is \(5533\), below \(5720\).** I do not have a counterexample from either of the other two hypotheses, or a proof of the conjecture. The classical results most relevant here are Kleitman’s cube diameter theorem, Harper’s vertex-isoperimetric theorem, and maximal-clique enumeration.

**Product benchmarks.** Kleitman’s theorem gives an exact check independent of any search. A \(t\)-intersecting family on \(m\) bits has Hamming diameter at most \(m-t\). Writing \(r=\lfloor(m-t)/2\rfloor\), the sharp size bound is
\[
K_t(m)=2^{m-t-2r}\sum_{j=0}^{r}\binom{t+2r}{j}.
\]
It is attained by requiring at most \(r\) omissions on \(t+2r\) designated bits. Complementation gives the union analogue. Maximizing \(K_p(k)K_q(n-k)\) over the feasible splits gives \(5720,4092,71796,7540\) for the four parameter triples in the question, respectively.

**Triangle fibres: an exact shadow certificate.** Use Harper’s simplicial order and write a tail point as \((e,S)\), where \(e\) is the first bit and \(S\subseteq[9]\). Then \(I_{260}\) consists of both slices with \(|S|\le3\), and \(I_{512}\) consists of both slices with \(|S|\le4\). The radius-two neighborhood of \(I_{260}\) is \(|S|\le5\), leaving 260 points outside. The next point, \((0,U)\) with \(|U|=4\), covers exactly ten previously uncovered points: its six-element supersets in slice zero. Hence \(H_3(261)=250\).

More generally, **\(H_3(261+s)\le250-2s/5\)** for \(261+s\le512\). Each of the \(s\) further points has ten six-element supersets in its own slice. At most four were covered by \((0,U)\): two distinct four-sets have union of size at least five. Each six-set is counted at most \(\binom64=15\) times, so at least \(6s/15\) additional points are covered.

Now let \(261+s\) be the largest exceptional fibre. Each of the 19 ordinary omitted core sets is disjoint from some triangle edge, since the only covers of the triangle of size at most two are its three edges. Thus every ordinary fibre has size at most 250. Exactly \(1+4+\binom42=11\) are disjoint from the largest edge and have size at most \(250-2s/5\). The total is therefore at most
\[
3(261+s)+19\cdot250-11(2s/5)=5533-7s/5.
\]
Equality at \(s=0\) is explicit: take \(I_{261}\) on each edge and \(I_{250}\) elsewhere. Two exceptional tails omit at least two common bits because both have size at most four, and their core edges supply another common omission. Every pair involving an ordinary fibre is safe by \(H_3(261)=250\) and nesting. The core supplies the required two intersections throughout.

**Complement-swap symmetry.** Bron–Kerbosch maximal-clique enumeration is a classical exact method for the fused compatibility graph: all orbit weights are positive, so some maximum-weight clique is maximal. A useful preliminary deletion comes from testing a type against its own image. For either outer block size, their minimum intersection is
\[
|a-b|+|W\setminus\pi(W)|.
\]
Discard the type if this is below two. Also, once the family is invariant under complement-swap, checking intersection on every type pair already certifies union by duality. These reductions apply only to the invariant search, not to unrestricted extremizers.

**Unequal voting weights.** Classical subset-sum dynamic programming gives the residual value \(d\) exactly. An independent counting certificate for any promising profile pair is the polynomial
\[
\prod_{i=1}^{17}(x^{w_i}+y^{v_i}).
\]
Sum the coefficients of \(x^j y^k\) with \(j\ge T_w\) and \(k\ge T_v\): each factor chooses whether bit \(i\) contributes to the set’s first score or its complement’s second score. This gives an exact check on a proposed bitset count. I do not know a classical result that rules out these unequal-weight profiles or makes the complement-swap search exhaustive for the original conjecture.
