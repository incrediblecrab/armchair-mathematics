REPORT:

**\(\nu_5(D_{13})=6\): there is neither a deficit nor an excess.** Exactly 1,562 eligible exponent tuples, up to permutation, attain \(6\). One explicit witness is
\[
\left\langle\tau_2^6\tau_{31}\right\rangle_{13}
=\frac{871030895177}{1479074071160291328000000}.
\]
The fraction is reduced: its denominator is divisible by \(5^6\) but not \(5^7\), and its numerator is \(2\bmod 5\).

The upper bound comes from an exhaustive computation. Top degree requires \(\sum_i(a_i-1)=36\), so the 17,977 partitions of \(36\) index every eligible top-degree tuple up to permutation; off-degree integrals contribute denominator \(1\). Exact DVV recursion, counting labeled splits with multiplicity \(\prod_e\binom{m_e}{j_e}\), gave the following LCM after fraction reduction:
\[
D_{13}=1242988160064257774982107026685952000000
=2^{49}3^{18}5^6 7^4 11^2 13^2 17\cdot19\cdot23.
\]
At denominator valuations \(\nu_5=0,1,\ldots,6\), the respective tuple counts were \(835,972,1933,3856,4394,4425,1562\).

| Prime(s) | Maximum | Maximizing correlator | Reduced value |
|---|---:|---|---|
| 2, 3 | 49, 18 | \(\langle\tau_{37}\rangle_{13}\) | `1/5457911114581223249490739200` |
| 5 | 6 | \(\langle\tau_2^6\tau_{31}\rangle_{13}\) | `871030895177/1479074071160291328000000` |
| 7 | 4 | \(\langle\tau_3^4\tau_{29}\rangle_{13}\) | `369204680667251/13636826284246500397547520000` |
| 11 | 2 | \(\langle\tau_5^2\tau_{29}\rangle_{13}\) | `501161291/112248706149239901231513600` |
| 13 | 2 | \(\langle\tau_6^2\tau_{27}\rangle_{13}\) | `2311429623457/26016042979503830822572523520` |
| 17 | 1 | \(\langle\tau_8\tau_{30}\rangle_{13}\) | `227220239/77320407456567329367785472000` |
| 19 | 1 | \(\langle\tau_9\tau_{29}\rangle_{13}\) | `20790655141/2203631612512168886981885952000` |
| 23 | 1 | \(\langle\tau_{11}\tau_{27}\rangle_{13}\) | `1226648541119/18672878400761010042320191488000` |

For every prime \(p\ge29\), both the observed and predicted exponents are zero. Thus Conjecture 1.2(iii) holds at \(g=13\) for **every** prime \(p\ge5\); the earlier restricted family missed the \(5\)-adic maximum.
