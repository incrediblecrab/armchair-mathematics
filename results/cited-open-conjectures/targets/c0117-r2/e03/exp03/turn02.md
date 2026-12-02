REPORT:

**No counterexample:** all 665 full coefficients \(D=A-B\) were strictly positive for \(7\le m\le13\), \(n=m^2\), and \(m+1\le d\le n+1\). The smallest \(A/B\) occurred at \((m,n,d)=(13,169,170)\), **56 degrees above** the nearer side of the endpoint crossover at \(d=113,114\).

| \(m\) | Crossover degrees (last negative, first positive) | Minimizing \(d\) | Exact minimum \(A/B\) |
|---:|:---:|---:|---:|
| 7 | 35, 36 | 50 | 149791773607594375/119739214971054084 |
| 8 | 45, 46 | 65 | 2069935545805304716847/1690846842686529757952 |
| 9 | 56, 57 | 82 | 44343265190650844637295061/36878496797371613841885159 |
| 10 | 68, 69 | 101 | 1393356594687328405784474466599/1176445275514668032656629737650 |
| 11 | 82, 83 | 122 | 61511934922811016216764148613084636/52609382278279098591999688532114503 |
| 12 | 97, 98 | 145 | 3686096007887692144122272223809038772647/3187797736714616094305718121435042091664 |
| 13 | 113, 114 | 170 | 291516430022681476453585445814921298002967011/254554408061956449464250563798249236751671375 |

I computed the exact-width rows through 170 by differencing adjacent cumulative rows from Gessel’s determinant via the Toda recurrence, then summed every split in \(A=[x^d]P_{m-1}P_{n+1}\) and \(B=[x^d]P_mP_n\). Integer comparison of \(P_{n,j}-(m-1)^2P_{n,j+1}\), with \(d=m+j\), found exactly one sign change and no ties for each \(m\). On **both** sides of every crossover, the full coefficients satisfied \(A>2B\).

The endpoint crossover is therefore not a source of counterexamples in this range. Each band had its unique minimum at \(d=n+1\), although \(A/B\) did not decrease at every step for \(m\ge9\). The scan supports Conjecture 1.3 without proving it.
