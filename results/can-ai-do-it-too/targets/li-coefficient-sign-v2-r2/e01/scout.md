**Both questions have negative answers.** The spider \(S(15,12,2,1)\) is CPET, has only one leaf adjacent to its unique degree-4 vertex, and has coefficient \(+7\). The proposed 23-vertex caterpillar independently refutes Problem 4.9 with coefficient \(+5\). The 37-vertex forked seed, however, is **not** CPET: it misses \((19,9,9)\).

**Literature leads.** The older graph-theory search term is *arbitrarily vertex-decomposable trees*: the prescribed connected block sizes are exactly the CPET condition. Barth and Fournier’s *A degree bound on decomposable trees* is a relevant starting point. Dahlberg, She and van Willigenburg’s *Schur and e-positivity of trees and cut vertices* gives the useful direction of the spider reduction: every type realizable before straightening is realizable afterward, since the noncentral blocks from each branch fit consecutively on its replacement leg. This transfers a counterexample search for Problem 4.6 to spiders; it does **not** preserve the coefficient in Problem 4.9. For that, the older tool is Stanley’s power-sum inclusion–exclusion expansion. I do not know a pre-paper reference for either numerical counterexample; the certificates below are direct calculations, not literature attributions.

**CPET certificates.** It suffices to check types without ones: merge the ones into another part, realize that type, then peel leaves one at a time from the enlarged block. The all-ones type is immediate.

For the spider, reserve the largest part for the hub. Put one remaining 2 on the length-2 leg if available. The remaining parts fit on the two long legs exactly when some subset has sum \(s\le12\) and its complement has sum at most 15. All unused leg prefixes join the hub. For the caterpillar, take the indicated spine with 8 edges left and 11 right of the hub, two extra leaves at the hub and one at its right neighbor. With no singleton blocks, each extra leaf stays with its neighbor. Thus a spine cut is allowed at every prefix size except \(9,10,12\).

Here is a reproducible exhaustive certificate for both calculations. The spider bitset records attainable subset sums; the caterpillar recurrence chooses the last block of a prefix.
```python
from functools import cache

def parts(n, lo=2):
    if n == 0:
        yield ()
    for x in range(lo, n + 1):
        for rest in parts(n - x, x):
            yield (x,) + rest

def spider(p):
    q = list(p[:-1])  # ascending parts; largest reserved for hub
    if 2 in q:
        q.remove(2)
    bits = 1
    for x in q:
        bits |= bits << x
    return any((bits >> s) & 1 for s in range(max(0, sum(q) - 15), 13))

@cache
def caterpillar(p):
    return not p or (sum(p) not in (9, 10, 12) and any(
        caterpillar(p[:i] + p[i+1:]) for i in range(len(p))))

for n, check, count in [(31, spider, 1238), (23, caterpillar, 253)]:
    types = list(parts(n))
    assert len(types) == count and all(map(check, types))
```

**Coefficient certificates.** Write \(k=(n-3)/2\). In Stanley’s expansion, a set of \(r\) cut edges contributes only if exactly one component \(B\) is odd and \(|B|\ge3\). Its contribution is then \((-1)^k(-2)^r|B|\): expanding the signed power sums by \(tE'(t)/E(t)\), each even component supplies a factor of magnitude 2 and the odd component supplies its order. Marking one vertex \(v\) of \(B\) gives the proposed summand \((-1)^{k+m_v}(1-2^{\deg(v)}I_v)\): eligible cuts sum to \((1-2)^{m_v}\), and forcing all incident edges to be cut removes the singleton case.

| Tree | \(k,m_{\rm hub}\) | Grouped marked-vertex contributions | Coefficient |
|---|---:|---|---:|
| Spider | \(14,14\) | Hub \(1\); legs of lengths \(15,12,2,1\) give \(29,-22,-2,1\) | **7** |
| Caterpillar | \(10,10\) | Hub and its leaves \(3\); left arm \(-14\); right neighbor and its leaf \(-2\); remaining right tail \(18\) | **5** |

The entries can be checked along each arm: moving the mark across an edge flips the parity of \(m_v\), and at a degree-2 vertex \(I_v=1\) exactly when the tipward tail has even order.

**Forked-seed obstruction.** For type \((19,9,9)\), neither 3-edge tine can be cut off, even partially: that would create a component of size at most 3. The two hub leaves must likewise stay attached. Contracting these forced groups leaves a weighted path, from the 8-edge tip, with weights
\[
(1^8,4,1^6,3,4,1^{12}).
\]
Its positive prefix sums are \(1\!:\!8,\ 12\!:\!18,\ 21,\ 25\!:\!37\). The first block would have to end at **9 or 19**, neither of which occurs. This rejects the seed without a rooted-tree search.
