REPORT:

The mixed signs do not produce a negative linear coefficient. For every \(n\ge2\), with \(\lambda=(3n,2n-1,\ldots,1)\) and \(\mu=(1)\), the supplied linear-coefficient formula simplifies to
\[
L_n=[t]\,|\mathrm{ShPP}_{\lambda/\mu}(t-1)|
=\left(2^{2n-1}-\frac{n-1}{3n-1}\right)
  \frac{(3n-1)!(2n-1)!}{(5n-1)!}>0.
\]

**Independent check from the filling definition.** For \(n=2\), label the 11 cells of \((6,3,2,1)/(1)\) in row-major order. Enumerating cell orders by appending any cell whose left and upper neighbors, when present, have already appeared gives descent counts
\[
(h_0,\ldots,h_5)=(1,19,75,89,33,3).
\]
Sorting a filling by entry and breaking ties by label gives one such order, with a strict increase required at each descent. Thus the exact filling polynomial is \(\sum_{d=0}^5 h_d\binom{t+10-d}{11}\). Its linear coefficient is \(\sum_d(-1)^dh_d/(11\binom{10}{d})=13/840\), agreeing with the formula. Its other positive-degree coefficients are positive as well.

**Why the cancellation stops short.** Put \(p=3n,\ r=2n\). In the supplied formula the deadlines are \(Y_l=l\), and \(C_j=2^{r-j-1}-\mathbf1_{j=1}\): the decreasing sequences are subsets of \(\{1,\ldots,r-j-1\}\), with the empty choice excluded only for \(j=1\). Consequently
\[
S(x)=\sum_{h=0}^{r-2}(2x)^h-x^{r-2},\qquad
1+(2x-1)S(x)=x^{r-2}\bigl(1+(2^{r-1}-2)x\bigr).
\]
The resulting integral for \(L_n\) is \(B(p-1,r)+(2^{r-1}-2)B(p,r)\), a sum of positive terms giving the displayed factorial formula.

Relative to the base \(A_n=1/(2n\binom{3n}{2n})\), Stirling’s formula gives \(L_n/A_n\sim(\sqrt5/2)(2916/3125)^n\). Thus the signed terms cancel asymptotically all of the base, but the surviving coefficient is **\(L_n>0\)**. This rules out the proposed linear witness at every rank; it does not settle higher degrees for the whole family or the general conjecture.
