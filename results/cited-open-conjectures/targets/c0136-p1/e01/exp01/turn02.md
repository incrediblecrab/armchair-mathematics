REPORT:

**None of the five genus-21 integrals is a counterexample.** The lcm of their reduced denominators has 5-adic valuation **9**, below the conjectured \(\nu_5(D_{21})=10\).

For \(I_i=\langle\tau_2^i\tau_7^{10-2i}\tau_{12}^i\rangle_{21}\), I computed \(C_i=24^{21}21!\,(5!!)^i(15!!)^{10-2i}(25!!)^i I_i\) by memoized DVV recursion in exact integer arithmetic. The scaling factor has valuation \(24+i\), giving:

| \(i\) | \(\nu_5(C_i)\) | \(C_i\bmod 5^{14+i}\) | \(\nu_5(\operatorname{denom} I_i)\) |
|---:|---:|---:|---:|
| 1 | 17 | 0 | 8 |
| 2 | 18 | 0 | 8 |
| 3 | 18 | 0 | 9 |
| 4 | 19 | 0 | 9 |
| 5 | 21 | 0 | 8 |

The exponent peaks at \(i=3,4\) and drops back to 8 at \(i=5\). This rules out the proposed family, not a violation elsewhere in genus 21.
