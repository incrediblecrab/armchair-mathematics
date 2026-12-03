REPORT:

None of the 11 block inflations is a counterexample. Across the 11 polynomials \(\Omega(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\), **all 728 nonconstant coefficients are strictly positive**, and all constant terms are zero.

The uniform block vector \((3,3,3,3,3)\) has slope \(1491157/97045398450\). At every position, increasing the block length from 2 to 3 to 4 strictly decreased the slope. Changing the fourth block had the largest effect in both directions.

| Block changed | Slope at length 2 | Slope at length 4 |
|---|---:|---:|
| \(B_1\) | \(2993/95611230\) | \(13352401/1719089915400\) |
| \(B_2\) | \(15077/478056150\) | \(92631907/12033629407800\) |
| \(B_3\) | \(25321/764889840\) | \(242793/33426748355\) |
| \(B_4\) | \(11591/347677200\) | \(2415687/334267483550\) |
| \(B_5\) | \(25153/764889840\) | \(4964199/668534967100\) |

The minimum occurred at \((3,3,3,4,3)\), giving the 79-cell shape \((16,15,14,13,12,11,7,6,5,4,3,2,1)/(9,8,7,3,2,1)\). Its first filling counts were \(\Omega(0),\ldots,\Omega(3)=0,1,51702,599391144\).

For each shape, I counted sublevel chains by shifted-diagram inclusion, took \(C_j=\Delta^j\Omega(0)\), and expanded \(\sum_j C_j\binom tj\) in the monomial basis using exact integer arithmetic after scaling by \(d!\). Thus the sign test rules out every degree, not just the slope. This settles the specified pilot in favor of positivity, not the general conjecture.
