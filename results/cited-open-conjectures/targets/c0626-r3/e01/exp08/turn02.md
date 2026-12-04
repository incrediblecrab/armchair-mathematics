```python
from itertools import product
from math import comb, prod

motifs = [
    ((0,0,0,2), (0,2,2,0), (0,2,0,2), (2,0,2,2)),
    ((0,0,2,0), (2,0,2,2), (0,0,2,0), (2,0,2,2)),
    ((0,2,2,0),)*4,
]

def transitions(row, bit):
    edges = [[] for _ in range(3)]
    for x in product(*(range(v+1) for v in row)):
        a,b,c,d = x
        p = (-bit-a+b-c-d) % 3
        edges[p].append(((c-d) % 3, sum(x), prod(comb(v,u) for v,u in zip(row,x))))
    return edges

def diagonal(motif, bit, periods, degree):
    # Entry s counts indexed choices with both boundary residues equal to s.
    period = [transitions(row, bit) for row in motif]
    diag = []
    for s in range(3):
        dp = {(s,0): 1}
        for edges in period * periods:
            nxt = {}
            for (p,k), count in dp.items():
                for q,h,m in edges[p]:
                    if k+h <= degree:
                        key = (q,k+h)
                        nxt[key] = nxt.get(key,0) + m*count
            dp = nxt
        diag.append(dp.get((s,degree),0))
    return diag

for motif in motifs:
    print("motif:", motif)
    # A base walk and a pump at the SAME state concatenate, without
    # ever selecting the global singleton. Try the shorter pump first.
    for base,pump in [(1,3), (4,9)]:
        A = diagonal(motif, 0, base, 8*base+1)
        B = diagonal(motif, 0, pump, 8*pump)
        print("base/pump periods", (base,pump), "base diagonal", A,
              "pump diagonal", B, "compatible states",
              [s for s in range(3) if A[s] and B[s]])
        if any(a*b for a,b in zip(A,B)):
            break
    else:
        print("not certified by either pump")
    print("independent rank-16 counts:",
          [sum(diagonal(motif,b,4,33-b)) for b in (0,1)])
```
