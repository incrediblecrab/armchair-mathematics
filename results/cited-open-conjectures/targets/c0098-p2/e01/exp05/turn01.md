```python
from itertools import combinations, product
from sympy import primitive_root

s = (0, 1, 1, 0, 1, 1)
pairs = list(combinations(range(6), 2))

def search(p):
    g = int(primitive_root(p))
    h = (p - 1) // 6
    C = [[pow(g, i + 6*j, p) for j in range(h)] for i in range(6)]
    tables = {}
    for i, j in pairs:
        coeff = []
        for u in C[j-i]:
            w = pow(1-u, -1, p)
            y = (s[j] + w*(s[i]-s[j])) % p
            coeff.append((p*y, w))
        table = []
        for a in range(p):
            for b in range(p):
                mask = (1 << (p*s[i]+a)) | (1 << (p*s[j]+b))
                for offset, w in coeff:
                    mask |= 1 << (offset + (b+w*(a-b)) % p)
                table.append(mask)
        tables[i,j] = table

    # z -> z - b0*x - (b1-b0)*y sets b0=b1=0.
    # A common nonzero height scaling sets the first nonzero remaining height to 1.
    best = {}
    tested = 0
    for pivot in range(4):
        for tail in product(range(p), repeat=3-pivot):
            b3,b2,b4,b5 = (0,)*pivot + (1,) + tail
            b = (0,0,b2,b3,b4,b5)
            mask = 0
            for i,j in pairs:
                mask |= tables[i,j][b[i]*p+b[j]]
            n = mask.bit_count()
            rays = len(set(zip(s,b)))
            key = (b3 != 0, rays)
            if key not in best or n < best[key][0]:
                best[key] = (n,b,mask)
            tested += 1
    assert tested == p**3+p**2+p+1

    for n,b,mask in best.values():
        P = [(0,0,0)] + [(t,t*s[i],t*b[i] % p) for i in range(6) for t in C[i]]
        assert len({x for x,y,z in P}) == p
        direct = 0
        for (x,y,z),(X,Y,Z) in combinations(P,2):
            w = pow(X-x,-1,p)
            direct |= 1 << (p*((Y-y)*w % p) + (Z-z)*w % p)
        assert direct == mask
    n,b,mask = min(best.values())
    print("p,g,classes =", p,g,tested,
          "; minima by (b0!=b3, distinct rays) =",
          {k:best[k][0] for k in sorted(best)},
          "; minimizer =", b, flush=True)
    if p == 7 or n <= p:
        print("normalized directions (1,y,z):",
              [divmod(i,p) for i in range(p*p) if mask >> i & 1], flush=True)

for p in (7,13,19,31,37,43,61):
    search(p)
```
