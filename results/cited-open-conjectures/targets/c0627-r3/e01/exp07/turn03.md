REPORT:

**The alternating-split family cannot produce a counterexample.** At the proposed starting point \((q,r,k,d)=(4,5,5,1)\), the 35-term sequence has exactly **\(N_{20}=3{,}158{,}644\)** indexed zero-sums. The counts for \(\beta=0,1,2,3\) are respectively \(551{,}442,\ 1{,}273{,}762,\ 807{,}552,\ 525{,}888\), confirmed by direct multiplicity enumeration. None uses zero edges, but **2,574 use exactly one edge**. One such selection has basis, complementary, and outgoing-edge counts
\[
x=(0,3,2,3,2),\qquad y=(2,1,3,0,3),\qquad v=(1,0,0,0,0).
\]
Its length is 20 and its integer coordinate sums are \((8,12,8,12,8)\), all zero modulo 4.

**There is an explicit witness for every parameter, not just the cases searched.** Write \(A=d,\ B=q-d\), with \(0<d<q\), and start the alternating edge caps at \(A\). For odd \(r=5+2t\), use the following counts:
  
| Counts | First five sites | Each of the \(t\) additional pairs |
|---|---|---|
| \(x\) | \((B,A,B,0,A)\) | \((A,B)\) |
| \(y\) | \((0,A,B,0,0)\) | \((A,B)\) |
| \(v\) | \((A,B,A,B,0)\) | \((0,0)\) |

All counts respect the caps. The first five sites supply \(5q\) terms and each pair adds \(2q\), giving exactly \(rq\). With \(Y=\sum_i y_i=(t+1)q\), coordinate \(i\) is \(x_i+Y-y_i+v_{i-1}+v_i\), taking edge indices cyclically. This equals \((t+2)q\) on the first five sites and \((t+1)q\) everywhere else. This pattern alone contributes exactly
\[
\left[\binom{q-1}{A}\binom{q-1}{B}\right]^{(r-1)/2}>0
\]
indexed subsequences.

For even \(r\), repeat \(x=y=(B,A)\) and take no edges: the length is \(rq\) and every coordinate is \(rq/2\), a multiple of \(q\). For \(r=3\), take \(x=(B,A,0),\,y=(B,A,B),\,v=(A,0,0)\), giving length \(3q\) and coordinates \((2q,2q,q)\). For \(r=1\), take \((x,y,v)=(q-2,1,1)\). At the endpoints \(d=0,q\), selecting all complementary and edge copies and no basis copies gives \(rq\) terms in blocks of \(q\) identical elements.

Thus the restored edges defeat the proposed obstruction throughout this family. This rules out the hypothesis as a counterexample strategy; it does not settle Conjecture 1.1 for other sequences.
