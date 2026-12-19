REPORT:

**No counterexample in the six prescribed cases.** The three equal Weyl subtractions exceed the identity contribution at **every** degree \(0\le d\le D\), where \(D\) is the nominal degree below. Nevertheless, the full signed total is strictly positive for \(2\le d\le D-2\) and zero at \(0,1,D-1,D\). Across the six cases this gives **1,228 positive coefficients, 24 zeros, and no negatives**. The proposed cancellation mechanism occurs, but it does not disprove Haglund’s conjecture.

The first positive degree shows how narrowly the other permutations compensate. Each row gives the exact signed contributions at \(d=2\); “other fixed” means all remaining permutations fixing both endpoints.

| \(h\) | \(k\) | \(D\) | Identity | Three swaps | Other fixed | Endpoint-moving | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 118 | 6,419 | −8,463 | 2,330 | −284 | **2** |
| 3 | 3 | 170 | 6,598 | −8,697 | 2,394 | −293 | **2** |
| 4 | 2 | 171 | 10,814 | −14,346 | 3,984 | −450 | **2** |
| 4 | 3 | 239 | 11,005 | −14,598 | 4,054 | −459 | **2** |
| 5 | 2 | 232 | 15,941 | −21,168 | 5,880 | −651 | **2** |
| 5 | 3 | 316 | 16,132 | −21,420 | 5,950 | −660 | **2** |

At degree zero the same decomposition is \(27-36+10-1=0\) in all six cases. Thus omitting the endpoint-moving permutations would give the wrong answer even at the constant term.

**Exact signed totals in every degree.** I solved the six-variable first Macdonald eigen-equation downward on the dominance interval (11 states for \(h=3\), 14 each for \(h=4,5\)), with top coefficient \(C=\prod_{c\in\mu}[\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]_q\) from (1.1). All polynomial divisions had zero remainder. I then extracted the coefficient of \(x^{\lambda+(5,4,3,2,1,0)}\) after multiplication by the Vandermonde, including all \(720\) permutations.

The following compact data specify the resulting six Schur coefficients, so any individual signed total can be recovered without rerunning the eigen-equation. With \([j]_q=1+\cdots+q^{j-1}\), each row gives
\[
F_{\mu,\lambda}^{(k)}(q)
=q^2 C\,\frac{\prod_{u\in U}[u]_q}{\prod_{v\in V}[v]_q}\,R(q).
\]
The list \(r=(r_0,\ldots,r_m)\) gives the lower half of \(R\): its coefficient at degree \(i\), for \(0\le i\le2m\), is \(r_{\min(i,2m-i)}\).

```text
(h,k)  U ; V ; r
(3,2)  2,3,3,6,6 ; 4,5,10,12,15 ;
       2,-1,2,3,-3,5,3,-3,10,0,-1,9
(3,3)  2,2,2,3,8 ; 7,9,10,14,16,20 ;
       2,5,10,18,30,45,68,95,128,169,216,269,333,398,472,549,628,711,796,874,952,1021,1085,1139,1184,1214,1234,1239
(4,2)  2 ; 3,5,6,7,11,13,17 ;
       2,12,43,116,263,524,947,1580,2469,3650,5150,6980,9140,11610,14356,17323,20443,23626,26773,29774,32525,34924,36886,38337,39229,39529
(4,3)  2,2,2,2,2,3,5,9 ; 4,6,8,10,15,17,22 ;
       2,2,7,8,15,20,28,38,47,60,72,86,104,117,140,152,176,189,210,224,241,252,265,270,282,279,289
(5,2)  2,2,3,6 ; 4,7,12,14,19 ;
       2,2,6,7,11,14,18,23,27,34,38,44,51,53,61,61,67,67,71,69
(5,3)  2,2,2,3,3,8 ; 7,10,11,16,18,24 ;
       2,4,8,15,23,34,51,67,92,121,152,191,234,278,333,388,447,511,577,639,708,772,835,897,954,1001,1049,1084,1113,1136,1151,1153
```

The negative entries in the first residual \(R\) are not negative Schur coefficients: the sign counts above are for the expanded \(F_{\mu,\lambda}^{(k)}\), with its cell factors restored.
