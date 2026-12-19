REPORT:

**\(\nu_5(D_{24})=12\).** The proposed witness attains the bound, and the shortest-excess scan rules out a larger exponent. This genus–prime pair is not a counterexample.

For the labelled, top-degree integral \(I=\langle\tau_2^{12}\tau_{58}\rangle_{24}\), exact DVV gives
\[
I=\frac{129139395399620499887039631851}
        {2657981711053955778067366063254798336000000000000}.
\]
With \(C=24^{24}24!(5!!)^{12}117!!\) and \(N=CI\), the certificate is \(\nu_5(C)=30\) and \(N/5^{18}\equiv21\pmod{125}\). Thus \(\nu_5(I)=-12\); in fact \(5^{12}I\equiv121\pmod{125}\).

For the upper bound, I tested **all 711,184 partitions** of \(69\) of lengths \(3,8,\ldots,68\), retaining parts \(1\) and setting \(a_i=\mathrm{part}_i+1\). Normalized disconnected DVV followed by subtraction of proper labelled splits gave \(N\equiv0\pmod{5^{\nu_5(C)-12}}\) for every tuple. Exactly 1,333 tested tuples attained exponent 12: 11 of length 13 and 1,322 of length 18. None exceeded it. By the supplied lower-genus verification and shortest-excess reduction, any excess would have a shortest witness of length \(n\equiv1-2\cdot24\equiv3\pmod5\), which the scan exhausts.
