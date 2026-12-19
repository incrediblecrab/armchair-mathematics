REPORT:

**All three order-31 targets have unrestricted maximum \(1{,}024\), hence maximum density \(2^{-21}=2^{-|B|}\).** Changing the labels works for all three. None can give a counterexample; the general conjecture remains unresolved by this test.

Encode a binary polynomial by the integer whose bit \(j\) is its \(x^j\)-coefficient. Put \(p=x^5+x^2+1\) and \(q=p(x^5+x^3+1)\), encoded by \(37\) and \(1453\). Repeated left shifts with reduction give \((x^{30},x^{31})=(18,1)\bmod p\) and \((726,1)\bmod q\).

| Target \(D\), in the order given | Exact rank certificate on \(D\) |
|---|---|
| First, labels \(x^i\bmod q\) | After clearing the eight unit columns, columns \(10,14\) are \(8,512\): two distinct unit vectors. Rank \(8+2=10\). |
| Second, same labels | After clearing unit columns \(0,\ldots,6\), columns \(10,13,14\) are \(384,896,640\). On bits \(7,8,9\) these encode \(3,7,5\), which span all three bits. Rank \(7+3=10\). |
| Third, labels \((x^i,x^{5i})\bmod p\) | Columns \(0,4,5,6,21\) have independent first blocks \(1,16,5,10,24\). Clearing them leaves second blocks \(11,27,28,13,15\) at \(10,15,16,25,26\). XOR elimination gives \(11,16,7,1,3\), with distinct leading bits. Rank \(5+5=10\). |

Translation by one multiplies the labels by \(x\) in the first two cases and by \((x,x^5)\) blockwise in the third. Since \(x^{31}=1\) in both rings, these are invertible cyclic shifts. Thus all \(3\cdot31=93\) translated hosts have rank ten.

For the upper bound, write \(X=G\setminus S_1\) and \(Y=G\setminus S_2\). The paper’s condition is exactly \(X\cup Y\subseteq D+t\) for some \(t\). If \(X\ne Y\), then \(X\triangle Y\) is a nonempty subset of that independent host, so its label XOR is nonzero. The omissions in any valid family therefore have distinct ten-bit XORs, giving at most \(1{,}024\) members. **Equality is attained** by taking every \(S\supseteq B\): there are \(2^{10}\) choices, and shift zero witnesses every pair.
