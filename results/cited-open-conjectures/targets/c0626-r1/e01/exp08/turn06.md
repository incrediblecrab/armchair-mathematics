REPORT:

**No counterexample exists in either proposed automorphism family.** For every \(G=C_n^3\oplus C_2\) with \(n=2^a\ge4\), and every \(G=C_n^4\oplus C_3\) with \(n=3^a\ge9\), the specified sequence \(S=U\,F(U)\) has \(N_{D+1}(S)>0\) for every automorphism \(F\). The product-of-two-atoms hypothesis is therefore ruled out; the general conjecture remains undecided.

**Exact exchange test.** Here \(D=rn-1\), where \(r\) is the number of long axes, so the target is \(rn=D+1\) and \(|S|=2D\). For axis orders \(n_i\), the two possible lengths of a selection from \(U\) with sum \(x\) are
\[
h_d(x)=d+\sum_i[x_i-d]_{n_i},\qquad d\in\{0,1\}.
\]
Thus \(\lvert h_b(x)-h_d(Fx)\rvert=1\) certifies a target: exchange equal-sum selections between the atoms, taking the complement if the exchange gives length \(D-1\).

| Group | Ordered automorphisms covered | Exact result |
|---|---:|---|
| \(C_4^3\oplus C_2\) | 5,505,024 | \(1290\le N_{12}(S)\le11463\); both extrema attained |
| \(C_8^3\oplus C_2\) | 2,818,572,288 | Every \(F\) gives a 24-term zero sum |
| \(C_9^4\oplus C_3\) | 13,704,113,752,219,837,440 | Every \(F\) gives a 36-term zero sum |

At \(n=4\), the minimum is attained with images of the successive axes \((1,0,0,0),(0,1,0,0),(1,1,3,0),(2,2,0,1)\). A separate indexed-subsequence count gave exactly **1,290**. At \(n=9\), the one-axis exchange tests left 108 long-column assignments modulo source permutations; all 108 admitted an exchange independent of the short column.

**Why this covers higher powers.** Write \(A\) for the long-to-long matrix of \(F\), using row vectors. At modulus \(b\), a pure-long witness is a pair of digit vectors \(u,v\in\{0,\ldots,b-1\}^r\) with \(u+vA=0\bmod b\) and \(\sum_i(u_i+v_i)=rb\). Scaling these block counts by \(n/b\) gives the target at exponent \(n\) whenever \(p\mid n/b\), since that factor kills the short coordinate. The exact digit census, modulo permutations of the long source axes, was:

| \((p,r)\) | Invertible bases mod \(p\) | Pure-long witness at \(b=p\) | No such witness, but every carry attainable | Remaining |
|---|---:|---:|---:|---:|
| \((2,3)\) | 28 | 4 | 21 | 3 |
| \((3,4)\) | 1,010,880 | 959,184 | 51,696 | 0 |

“Every carry attainable” means that for each \(t\in\mathbb F_p^r\), some digits satisfy \(u+vA=t\) and \(\sum_i(u_i+v_i)=r(p-1)\); this is checked by enumerating \(v\) and setting \(u=[t-vA]_p\). A target at exponent \(m\) then lifts to exponent \(pm\): keep its selected terms and add \(mu_i,mv_i\) copies from the long blocks, choosing \(t\) to cancel the carry. The length becomes \(rpm\), and no block uses more than \(pm-1\) copies. Finally, **all 512 mod-4 lifts of each of the three remaining binary bases** had a pure-long witness at \(b=4\). Together with the base cases, this exhausts both families.
