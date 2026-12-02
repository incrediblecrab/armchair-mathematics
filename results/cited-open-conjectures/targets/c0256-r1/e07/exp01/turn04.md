REPORT:

**All eight splits \(o=321,\ldots,328\) are infeasible.** The active-step hypothesis succeeds by applying it to the full 641-point mask \(A\), where the odd and even parts must share the same forced steps. The certificate below does not depend on a SAT timeout or on the smaller-group searches.

Work in \(G=\mathbb Z_{1024}\). Suppose \(A\) is cube-free, with \(o\) odd and \(e=641-o\) even elements. Put \(P=\{a\in A:2a\in A\}\) and \(S=\{0\}\cup\{\pm3a:a\in P\}\). There are exactly \(2e\) preimages of \(A\) under doubling, so \(|P|\ge641+2e-1024\). Since \(0\notin A\) and tripling is bijective, **\(|S|\ge244\)** even in the weakest split, \(o=328\).

**First, \(S+S\) is disjoint from \(A\).** For \(a\in P\), no triple \(x,x+a,x+2a\) lies in \(A\): it would give \(B_3(x,a,a)\). The total deficit from two selected entries per triple is \(2(1024)-3(641)=125\). Whenever \(x\notin A\) but \(x+3a\in A\), the triple starting at \(x\) contributes at least one unit of deficit, because the triple starting at \(x+a\) cannot be full. Thus a shift by \(\pm3a\) loses at most 125 points. For every \(s\in S+S\), this gives
\[
|B_s|:=|A\cap(A-s)|\ge641-2(125)=391.
\]
Moreover, \(B_s\) contains an even element: the even overlap is at least \(2e-512\ge114\) for even \(s\), and \(e+o-512=129\) for odd \(s\).

If \(s\in A\), then \(B_s\) is sum-free, since \(x,y,x+y\in B_s\) give \(B_3(s,x,y)\subseteq A\). But a sum-free \(B\subseteq G\) containing an even element has size at most **384**. Indeed, quotient by the stabilizer of \(B+B\). If its index is \(m\) and \(B\) occupies \(t\) cosets, Kneser gives \(2t-1\le m-t\); index two would put \(B\) entirely in the odd coset. Over \(m=4,8,\ldots,1024\), the exact maximum of \((1024/m)\lfloor(m+1)/3\rfloor\) is 384. This proves the disjointness, hence \(|S+S|\le383\).

**Second, no stabilizer of \(S+S\) permits that bound.** For stabilizer order \(h=1,2,4,8,16,32,64\), Kneser and \(|S|\ge244\) give the respective lower bounds
\[
(2\lceil244/h\rceil-1)h
=487,\ 486,\ 484,\ 488,\ 496,\ 480,\ 448.
\]
Every value exceeds 383. For \(h\ge128\), the stabilizer contains every multiple of eight and lies in \(S+S\), since \(0\in S+S\). Yet \(A\) contains a multiple of eight: each selected residue \(2\bmod4\) has two odd halves \(t\), each requiring \(t\) or \(3t\) to be omitted by \(B_3(t,t,t)\). Thus at most \(512-o\) such residues are selected, leaving at least \(e-(512-o)=129\) selected multiples of four. Only 128 are \(4\bmod8\).

This exhausts the stabilizer orders and excludes every split. **No counterexample was found.** Together with the supplied reductions and the 640-point construction, the result gives maximum 640 at \(N=1024\); the computation does not settle larger powers.
