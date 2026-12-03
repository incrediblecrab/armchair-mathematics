REPORT:

**Stanley’s statement is true for \(n=4\) and \(n=5\).** Capping the gaps preserves every Schur coefficient polynomial up to an explicit translation of its index. The resulting finite enumeration found no negative coefficient of \(t^k s_\mu\).

| \(n\) | Reduced weights | Endpoint choices examined | Tied exponents | Odd-sign terms | Positive bins | Cancelled bins | Negative bins |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 27 | 1,728 | 264 | 54 | 1,191 | 3 | 0 |
| 5 | 256 | 262,144 | 45,576 | 15,040 | 104,792 | 144 | 0 |

A bin is a triple \((\lambda,\mu,k)\). Cancelled bins received terms of both signs and summed to zero; bins never reached are also zero.

**Why the reduction is exhaustive.** Let \(g_i=\lambda_i-\lambda_{i+1}\), and define \(\bar\lambda\) by \(\bar\lambda_n=0\) and \(\bar\lambda_i-\bar\lambda_{i+1}=\min(g_i,n)\). Write \(c=\lambda-\bar\lambda\). For any endpoint choice in \(\prod_{i<j}(x_i+t x_j)\), the increment vector \(a\) satisfies \(0\le a_j\le n-1\). At every cut \(i\) where \(g_i>n\), and for all \(p\le i<q\),
\[
(\bar\lambda_p+a_p)-(\bar\lambda_q+a_q)\ \ge\ n-(n-1)=1.
\]
Thus no exponent crosses or ties across such a cut. Between cuts, \(c\) is constant. Adding \(c\) back therefore preserves every tie and sorting sign, and gives
\[
\operatorname{sort}_{\downarrow}(\lambda+a)
=\operatorname{sort}_{\downarrow}(\bar\lambda+a)+c.
\]
The number \(k\) of right endpoints is unchanged. Hence every surviving term undergoes the **same injective relabeling** \(\mu\mapsto\mu+c\), preserving cancellations degree by degree. This also accounts for arbitrary \(\lambda_n\).

**Exact verifier.** Multiplication by \(\Delta=\prod_{i<j}(x_i-x_j)\) turns the defining symmetrization into an alternation. A repeated exponent gives zero; otherwise the alternant divided by \(\Delta\) is the sorting sign times \(s_{\operatorname{sort}_{\downarrow}(\lambda+a)-(n-1,\ldots,0)}\). The following enumerates those terms using integer arithmetic:

```python
from collections import defaultdict
from itertools import combinations, product

for n in (4, 5):
    pairs = list(combinations(range(n), 2))
    rho = range(n - 1, -1, -1)
    choices = []
    for bits in product((0, 1), repeat=len(pairs)):
        a = [0] * n
        for pair, bit in zip(pairs, bits):
            a[pair[bit]] += 1
        choices.append((a, sum(bits)))

    weights = ties = odd = positive = cancelled = negative = 0
    for gaps in product(range(2, n + 1), repeat=n - 1):
        lam = tuple(sum(gaps[i:]) for i in range(n))
        weights += 1
        bins = defaultdict(int)
        for a, k in choices:
            b = tuple(x + y for x, y in zip(lam, a))
            if len(set(b)) < n:
                ties += 1
                continue
            parity = sum(b[i] < b[j] for i, j in pairs) % 2
            odd += parity
            mu = tuple(x - r for x, r in zip(sorted(b, reverse=True), rho))
            bins[mu, k] += 1 - 2 * parity

        positive += sum(v > 0 for v in bins.values())
        cancelled += sum(v == 0 for v in bins.values())
        negative += sum(v < 0 for v in bins.values())

    print(n, weights, weights * len(choices), ties, odd,
          positive, cancelled, negative)
    assert negative == 0
```
