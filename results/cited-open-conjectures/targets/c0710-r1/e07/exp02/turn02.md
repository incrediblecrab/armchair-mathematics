REPORT:

No counterexample at \(N=57\) in either divisor family. The exact maximum was **12** in both searches. This excludes every primitive step with \(R(q)=128\) or \(256\), without a bound on \(q\). Together with the earlier exclusions, a 13-hit progression at \(N=57\) would need **\(R(q)\ge512\)**.

| Divisor family, \(q=DH\) | Distinct anchored slopes | Slope/window cases | Cases with 12 hits | Maximum |
|---|---:|---:|---:|---:|
| \(D/H\ge1,\ D>2,\ R(D)\le16\), pairs matched up to sign | 21,774 | 300,508 | 63 | 12 |
| \(1/2\le D/H<1,\ R(D)\le8\), pairs matched without sign | 8,906 | 125,426 | 63 | 12 |

The search covered 83,160 disjoint endpoint patterns. After absorbing the common multiplier into \(s=\gcd(k,k')^2D/H\), it tested 49,230,720 quadratic equations, plus the equal-multiplier linear cases. For every retained slope \(z=U/V\), it counted squares in \(U^2+jUV\) by integer square root in every 57-term window containing the endpoints. This preserves square status exactly: if the anchor root is \(x\), then the original term is \((x/U)^2(U^2+jUV)\).

The multiplier cutoff does not leave a large-\(q\) gap. In the first family, 13 roots occupy at most eight classes up to sign, forcing two disjoint pairs. If the root diameter is below \(D/2\), both pairs must have the same sum: their sums are multiples of \(D\) in an interval shorter than \(D\). The linear cases cover this with no multiplier bound. Otherwise \(x_{\min}<56H\), so \(x_{\max}^2<3192q\) and every paired sum or difference is less than \(113D\). In the second family, each agreeing pair satisfies \(k^2D/H<n\le56\), giving \(k\le10\). For \(R(q)=128\) or \(256\), the prime-power factors split into two products each having \(R\le16\); taking the larger as \(D\) puts the step in the first family.

An exact maximizer is \((N,q,a)=(57,24,1)\): its square indices are \(0,1,2,5,7,12,15,22,26,35,40,51\), with respective roots \(1,5,7,11,13,17,19,23,25,29,31,35\). That is a tie, not a counterexample. The tested families are exhausted; unrestricted \(N=57\) and the full conjecture remain open.
