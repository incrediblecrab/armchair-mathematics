```python
import gzip
import json
import math
import os
import time
from collections import Counter

root = "/home/runner/work/_temp/w/wilson-gaussian-ofygi4qd"
start = time.monotonic()
first_obstruction = None

def test_pair(n, mu, lam, terms):
    Q = max(a for a, b, c in terms)
    R = max(b for a, b, c in terms)
    M = max(2*R + 2, 2*n + 3)
    # Pack u^Q times each polynomial. Expanding (1-u)^(-n) bounds
    # every C_d digit; a j-fold difference increases this bound by <= 2^j.
    norm = sum(abs(c) for a, b, c in terms)
    bound = (norm * math.comb(Q + R*(M+R) + n, n)) << R
    width = (bound.bit_length() + 2 + 7)//8
    bits = 8*width
    B = 1 << bits
    denom = (1-B)**n
    f = [0]*(R+1)
    for a, b, c in terms:
        f[b] += c << (bits*(Q-a+n))

    def direct(d):
        x = sum(v << (bits*b*d) for b, v in enumerate(f) if v)
        quotient, rem = divmod(x, denom)
        assert not rem, (mu, lam, d)
        return quotient

    guard = int.from_bytes((b"\0"*(width-1) + b"\x80")*(Q + R*M + 1), "little")
    def negative(z):
        biased = z + guard
        bad = guard & ~biased
        if bad:
            i = ((bad & -bad).bit_length()-1)//bits
            c = ((biased >> (bits*i)) & (B-1)) - B//2
            assert c < 0
            return i-Q, c  # exponent of u, signed coefficient
        return None

    C = [direct(d) for d in range(R+1)]
    # For G_i(d)=[d choose i]_u, (E-u^i)G_i(d)=G_{i-1}(d)
    # with the shift coefficient understood via q-Pascal:
    # E G_i = u^i G_i + G_{i-1}. Thus the following is exactly the
    # triangular inverse A_j = C_j - sum_{i<j} [j choose i]_u A_i.
    v = C[:]
    A = []
    first = None
    neg_indices = []
    for j in range(R+1):
        A.append(v[0])
        witness = negative(v[0])
        if witness is not None:
            neg_indices.append(j)
            if first is None:
                first = (j, *witness)
        v = [v[i+1] - (v[i] << (bits*j)) for i in range(len(v)-1)]
    assert A[-1] != 0
    if R > n:
        # A_R is a nonzero multiple of (1-u)^(R-n).
        assert R in neg_indices

    actual = None
    checked = 0
    if first is not None:
        # Evaluate the recovered expansion, not new Macdonald specializations.
        # v[j] is ((E-1)...(E-u^(j-1)) C)(d).
        v = A[:]
        for d in range(1, M+1):
            v = [(z << (bits*j)) + (v[j+1] if j < R else 0)
                 for j, z in enumerate(v)]
            if d <= R:
                assert v[0] == C[d]
            if d == M:
                assert v[0] == direct(d)
            checked += 1
            w = negative(v[0])
            if w is not None:
                assert v[0] == direct(d)
                actual = (d, -w[0], w[1])  # q exponent
                break
    return R, M, first, neg_indices, checked, actual

for n in range(1, 12):
    with gzip.open(os.path.join(root, f"n{n}.json.gz"), "rt") as fp:
        rows = json.load(fp)
    certified = []
    failed = []
    by_degree = Counter()
    direct_checks = 0
    new_checks = 0
    for mu, lam, terms in rows:
        R, M, bad, neg_indices, checked, actual = test_pair(n, mu, lam, terms)
        if bad is None:
            certified.append([mu, lam])
        else:
            failed.append([mu, lam, R, bad, neg_indices, M])
            by_degree["R>n" if R > n else "R<=n"] += 1
            direct_checks += checked
            new_checks += sum(n == 11 or (d > n+1 and d != 2*n+1)
                              for d in range(1, checked+1))
            if first_obstruction is None:
                first_obstruction = (n, mu, lam, R, bad, neg_indices, terms)
                print("FIRST NEGATIVE A (u exponent):", first_obstruction, flush=True)
            if actual:
                print("WILSON COUNTEREXAMPLE (mu,lambda,(d,q exponent,coefficient),"
                      " [q degree,t degree,coefficient] numerator):",
                      mu, lam, actual, terms, flush=True)
                raise SystemExit
    with gzip.open(os.path.join(root, f"gaussian{n}.json.gz"), "wt") as fp:
        json.dump({"certified": certified, "failed": failed}, fp, separators=(",", ":"))
    not_row = [(mu, lam) for mu, lam in certified if len(mu) != 1]
    row_failed = [(mu, lam) for mu, lam, *_ in failed if len(mu) == 1]
    print("n", n, "certified", len(certified), "failed", len(failed),
          "failure split", dict(by_degree), "certified nonrow", len(not_row),
          "failed row", len(row_failed), "C_d tested on failures", direct_checks,
          "new vs research log", new_checks,
          "seconds", round(time.monotonic()-start, 1), flush=True)
    if not_row and len(not_row) <= 12:
        print("certified nonrow pairs:", not_row, flush=True)
```
