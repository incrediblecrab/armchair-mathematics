```python
from collections import Counter
from functools import cache
from math import factorial, prod
import numpy as np

def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for h in range(min(n, cap), 0, -1):
            for tail in partitions(n-h, h):
                yield (h,) + tail

@cache
def mn(beads, rho):
    if not rho:
        return int(beads == (2, 1, 0))
    h, tail = rho[0], rho[1:]
    ans = 0
    for i, b in enumerate(beads):
        a = b-h
        if a >= 0 and a not in beads:
            sign = (-1)**sum(a < c < b for c in beads)
            nxt = tuple(sorted(beads[:i] + beads[i+1:] + (a,), reverse=True))
            ans += sign * mn(nxt, tail)
    return ans

def character_data(mu):
    n = sum(mu)
    rho = list(partitions(n, n))
    ideal = sorted(p for p in rho if all(sum(p[:i]) <= sum(mu[:i])
                                         for i in range(1, len(mu)+1)))
    assert ideal[-1] == mu
    # All shapes in the ideal have width <= 3. Apply Murnaghan-Nakayama
    # to their conjugates, then undo the sign twist.
    beads = [tuple(sum(h >= j for h in p) + 3-j for j in (1, 2, 3))
             for p in ideal]
    X = np.array([[(-1)**(n-len(v)) * mn(b, v) for b in beads] for v in rho],
                 dtype=object)
    z = [prod(h**a * factorial(a) for h, a in Counter(v).items()) for v in rho]
    i, j = np.triu_indices(len(ideal))
    return ideal, rho, z, i, j, X[:, i]*X[:, j]

def compute(mu, data, Q, k=None):
    ideal, rho, z, i, j, pairchars = data
    n, m = sum(mu), len(ideal)
    T = 3 if k is None else 1
    fac = factorial(n)
    W = np.zeros((T, Q, len(rho)), dtype=object)
    for h, v in enumerate(rho):
        w = [1] + [0]*(Q-1)
        for a in v:
            for d in range(Q-1, a-1, -1):
                w[d] -= w[d-a]
        if k is None:
            b = v.count(1)
            layers = (1, b, b*(b+1)//2 + v.count(2))
        else:
            for a in v:
                shift = k*a
                for d in range(shift, Q):
                    w[d] += w[d-shift]
            layers = (1,)
        for u, f in enumerate(layers):
            W[u, :, h] = [x*f*(fac//z[h]) for x in w]

    # Frobenius expansion of the two Schur functions in (2.1).
    upper = W @ pairchars
    assert not np.any(upper % fac)
    upper //= fac
    G = np.empty((T, Q, m, m), dtype=object)
    G[:, :, i, j] = upper
    G[:, :, j, i] = upper
    assert np.array_equal(G[0, 0], np.eye(m, dtype=int))

    # Last Gram-Schmidt vector: leading Schur coefficient one, and
    # orthogonal to the span of every strictly dominated Schur function.
    P = np.zeros((T, Q, m), dtype=object)
    P[0, 0, -1] = 1
    for u in range(T):
        for d in range(Q):
            for a in range(u+1):
                for b in range(int(a == 0), min(d, n if k is None else d)+1):
                    P[u, d, :-1] -= G[a, b, :-1, :] @ P[u-a, d-b]

    # Full cell product (1.1), followed by multiplication by (1-q)^(-n).
    for row, width in enumerate(mu):
        for col in range(1, width+1):
            arm = width-col
            L = 1 + sum(x >= col for x in mu[row+1:])
            if k is None:
                if arm < Q:
                    for u in range(T-1, L-1, -1):
                        P[u, arm:] -= P[u-L, :Q-arm]
            else:
                e = arm+k*L
                if e < Q:
                    P[0, e:] = P[0, e:] - P[0, :Q-e]
    for _ in range(n):
        P = np.cumsum(P, axis=1, dtype=object)
    return P

def kind(v):
    total = sum(v)
    return ("negative" if total < 0 else "positive" if total > 0 else
            "cancellation_zero" if any(v) else "all_zero")

def sign(x):
    return int(x > 0)-int(x < 0)

prior = Counter()
for r in (2, 3, 4):
    mu = (3,)*r + (2, 2, 1, 1)
    data = character_data(mu)
    ideal = data[0]
    F = compute(mu, data, 36)
    bands = [Counter(), Counter()]
    effects = Counter()
    examples = {}
    negatives = []
    for h, lam in enumerate(ideal):
        nonhook_offdiag = lam != mu and len(lam) >= 2 and lam[1] > 1
        for k in range(2, 13):
            for band in (1, 2):
                for d in range(band*k, (band+1)*k):
                    v = tuple(int(F[u, d-u*k, h]) for u in range(band+1))
                    total, label = sum(v), kind(v)
                    bands[band-1][label] += 1
                    if band == 1 and nonhook_offdiag:
                        prior[label] += 1
                        prior["negative_B"] += int(v[1] < 0)
                    if total < 0:
                        negatives.append((h, k, d, v))
                    if band == 2:
                        a, b, e = v
                        effects[sign(a+b), sign(e), sign(total)] += 1
                        tags = []
                        if total > 0 and e < 0:
                            tags.append("smallest_positive_with_negative_E")
                        if total > 0 and min(v) < 0:
                            tags.append("smallest_positive_after_cancellation")
                        if label == "cancellation_zero":
                            tags.append("cancellation_zero")
                        if a == b == 0 and e != 0:
                            tags.append("quadratic_only")
                        for tag in tags:
                            item = (total, k, d, lam, v)
                            if tag not in examples or item < examples[tag]:
                                examples[tag] = item

    # Specialize the power-sum norms BEFORE solving. Check the entire k=2
    # slice through d=5 even without candidates, and every negative if found.
    bounds = {2: 5}
    for _, k, d, _ in negatives:
        bounds[k] = max(bounds.get(k, 0), d)
    for k, last in sorted(bounds.items()):
        direct = compute(mu, data, last+1, k)[0]
        for d in range(last+1):
            assert np.array_equal(direct[d], sum(F[u, d-u*k]
                                                 for u in range(d//k+1)))
        for h, kk, d, v in negatives:
            if kk == k:
                print("VERIFIED NEGATIVE", mu, ideal[h], k, d, v, int(direct[d, h]))
    print("r, dominated shapes:", r, len(ideal))
    print("linear band:", dict(bands[0]), "quadratic band:", dict(bands[1]))
    print("(sign(A+B),sign(E),sign(total)):", sorted(effects.items()))
    print("examples (total,k,d,lambda,(A,B,E)):", examples, flush=True)

print("previous nonhook off-diagonal control:", dict(prior))
assert prior == Counter(positive=4358, all_zero=185, negative_B=3169)
```
