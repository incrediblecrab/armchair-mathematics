REPORT:

**No counterexample in the 256 specified shapes.** For every \(6\le b\le9\) and \(1\le a\le64\), with \(\lambda=(b+a,b,b-2,b-4)\) and \(\mu=(b)\), the constant coefficient of \(\Omega(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) was zero and every coefficient in degrees \(1\) through \(m=a+3b-6\) was strictly positive.

| \(b\) | Positive coefficients across all 64 arms | \([t]\Omega\) at \(a=1\) | \([t]\Omega\) at \(a=64\) |
|---:|---:|---:|---:|
| 6 | 2,848 | \(181/27720\) | \(641/2223009432\) |
| 7 | 3,040 | \(1241/360360\) | \(11861/45909977400\) |
| 8 | 3,232 | \(47/24024\) | \(132991/547093897350\) |
| 9 | 3,424 | \(1451/1225224\) | \(19067/83009765475\) |

I counted weak fillings with labels \(1,\ldots,t\) by conditioning on the first arm label. An independent count using multichains of order ideals in the full shifted diagram agreed at every \(t=0,\ldots,m+1\). I expanded \(\sum_{k=0}^{m}\Delta^k\Omega(0)\binom{t}{k}\) in the monomial basis using integer arithmetic after scaling by \(m!\); the extra value at \(m+1\) checked the interpolation. Removing the joining inequality gave a nonnegative control polynomial with zero linear coefficient in every case.

At each \(b\), the linear coefficient strictly decreased at all 63 successive arm extensions, but never reached zero. The proposed counterexample mechanism is ruled out in the tested range; the computation supports, but does not prove, the general conjecture.
