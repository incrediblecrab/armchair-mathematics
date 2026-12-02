REPORT:

No connected width-10 interval has a negative or zero linear coefficient. All **167,054** connected intervals with \(\lambda_1=10\) had strictly positive linear coefficient. The exact minimum was **\(128/230945\)**, attained uniquely at \(\lambda=(10,9,8,7,6,5,4,3,2,1)\), \(\mu=\varnothing\). This is lower than the reproduced width-9 minimum of \(128/109395\), also unique at the full staircase.

The search covered all **352,716** intervals with \(\lambda_1\le 10\): 229,284 connected intervals had positive linear coefficient, 122,408 disconnected nonempty intervals had zero, and 1,024 empty intervals had zero. The row-major zeta sweep retained disconnected intermediates and counted every strict \(k\)-step chain. For the width-10 minimizer, with chain counts \(c_k\) and \(D=\mathrm{lcm}(1,\ldots,55)\), it gave
\[
\sum_{k=1}^{55}(-1)^{k-1}(D/k)c_k
=91{,}034{,}306{,}509{,}363{,}015{,}680
=D\cdot\frac{128}{230945}.
\]
An independent count of linear extensions by descents gave the same fraction.

Since \(L=\log Z\) is entrywise nonnegative throughout this staircase and \([t^j]Z^t=L^j/j!\), **no coefficient in any degree is negative for \(\lambda_1\le10\)**. This rules out the width-10 hypothesis. It supports the conjecture without settling it: any counterexample must have \(\lambda_1\ge11\).
