REPORT:
None of the 30 rectangle-plus-one-cell shapes is a counterexample. All 1,095 coefficients in degrees \(1\) through \(hw+1\) were strictly positive, and every constant term was zero.

At each fixed \(h+w\), the ratio \([t]\Omega_P/[t]\Omega_Q\) decreased strictly as \(h\) increased. Its minimum was **\(111431/260015\)** at aspect ratio \(h:w=11:3\), where \([t]\Omega_P=111431/223092870\) and \([t]\Omega_Q=1/858\). The smallest *unnormalized* linear coefficient instead occurred at \(7:7\), with value \(172657/2230928700\).

For each shape, I counted strict chains of ideals from \(\varnothing\) to \(P\) by length \(k\). A chain of length \(k\) specifies a filling once its \(k\) distinct labels are chosen from \(1,\ldots,t\), so the exact polynomial is \(\Omega_P(t)=\sum_k c_k\binom{t}{k}\). I expanded this in the monomial basis and independently checked each count at \(t=3\) using the flagged determinant. The extra cell suppresses the linear coefficient most in tall, narrow rectangles, but produces no sign failure in the tested range. This supports, but does not prove, the conjecture.
