```python
from pathlib import Path
from math import comb
from itertools import accumulate
import numpy as np

path = Path("/tmp/macdonald_box__g__6_oy/r2_separated.npz")
if not path.is_file():
    print("Separated numerator artifact unavailable; regenerate it next turn.")
else:
    M, n = 27, 12
    lines = gaps = small = positive = 0
    failed = []
    with np.load(path, allow_pickle=False) as data:
        for name in data.files:
            mu = tuple(map(int, name.split("_")))
            f = data[name]
            terms = [(*divmod(i, M), int(c)) for i, c in enumerate(f) if c]
            N = max(a for a, b, c in terms)
            B = max(b for a, b, c in terms)
            K = B + 1

            def specialize(k):
                h = [0] * (N*k+B+1)
                for a, b, c in terms:
                    h[a*k+b] += c
                for _ in range(n):
                    h = list(accumulate(h))
                    assert h.pop() == 0
                return h

            for k in range(1, K):
                h = specialize(k)
                small += len(h)
                positive += sum(c > 0 for c in h)
                if min(h) < 0:
                    d = next(i for i, c in enumerate(h) if c < 0)
                    print("CANDIDATE", (6,4,2), mu, k, d, h[d])
                    raise SystemExit

            # For larger k, each line and each triangular gap region has a
            # fixed active set in the truncated-binomial coefficient formula.
            hs = [specialize(K+s) for s in range(n)]
            def val(s, d):
                h = hs[s]
                return h[d] if 0 <= d < len(h) else 0
            negline = neggap = 0
            for A in range(N+1):
                for b in range(B):
                    L = [val(s, A*(K+s)+b) for s in range(n)]
                    cc = []
                    while L:
                        cc.append(L[0])
                        L = [v-u for u, v in zip(L, L[1:])]
                    negline += min(cc) < 0
                    lines += 1
                # k=K+x+y, d=A*k+B+x,  x,y >= 0.
                tri = [[val(x+y, A*(K+x+y)+B+x) for y in range(n-x)]
                       for x in range(n)]
                cc = []
                while tri:
                    row = tri[0]
                    while row:
                        cc.append(row[0])
                        row = [v-u for u, v in zip(row, row[1:])]
                    tri = [[v-u for u,v in zip(row1,row2)]
                           for row1,row2 in zip(tri,tri[1:])]
                neggap += min(cc) < 0
                gaps += 1
            if negline or neggap:
                failed.append((mu, negline, neggap))
            print("mu,q-degree,t-degree,nonzero-terms,negative-Newton-lines/gaps",
                  mu, N, B, len(terms), negline, neggap)
    print("r=2 small-k coefficients, positive, all-k lines, gaps, inconclusive regions:",
          small, positive, lines, gaps, failed)
```

