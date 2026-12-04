```python
from math import gcd

a, b, c, d, e = steps = tuple(256**i for i in range(5))
origin = 96 * sum(steps)
p02 = (-b-c, -b, a-c)
p24 = (-b, c-b)
p26 = tuple(x+d-a for x in p02) + tuple(x+e-a for x in p24)
p05 = (a-d, e-d)
p35 = (-a-c, b-c, -d, e-a-d)

def add_product(out, src, shifts):
    for s in shifts:
        for x, v in src.items():
            y = x+s
            out[y] = out.get(y, 0) + v

def center(x, h, r, v, k):
    u = [(x//s) % 256 - 96 for s in steps]
    u[4] -= r+v+k
    return tuple(u) + (r+k-h,)

def run(r, v, m):
    base = {origin: 1}
    for _ in range(m):
        nxt = {}
        add_product(nxt, base, p35)
        base = nxt
    layers = [base]
    for marked in [False]*r + [True]*v:
        nxt = [{} for _ in range(len(layers)+1)]
        linear = p02 + (tuple(x+e for x in p02) if marked else ())
        for h, row in enumerate(layers):
            add_product(nxt[h], row, p26)
            add_product(nxt[h+1], row, linear)
        layers = nxt

    for k in range(1, 7):
        nxt = [row.copy() for row in layers] + [{}]
        for h, row in enumerate(layers):
            add_product(nxt[h+1], row, p05)
        layers = nxt
        assert sum(sum(row.values()) for row in layers) == 4**m * 8**r * 11**v * 3**k
        counts = [0]*6
        best = [None]*6
        for h, row in enumerate(layers):
            for j, s in enumerate(steps):
                for x, L in row.items():
                    R = row.get(x+2*s, 0)
                    if not R:
                        continue
                    M = row.get(x+s, 0)
                    num, den = M*M, L*R
                    counts[j] += 1
                    if num < den:
                        print("FAIL (r,v,m,k), direction, center, LMR, determinant:",
                              (r,v,m,k), j+1, center(x+s,h,r,v,k), (L,M,R), num-den)
                        return False
                    old = best[j]
                    if old is None or num*old[1] < den*old[0]:
                        best[j] = (num,den,x+s,h,L,M,R)
            if h+2 < len(layers):
                mid, low = layers[h+1:h+3]
                for x, R in row.items():
                    L = low.get(x, 0)
                    if not L:
                        continue
                    M = mid.get(x, 0)
                    num, den = M*M, L*R
                    counts[5] += 1
                    if num < den:
                        print("FAIL (r,v,m,k), direction, center, LMR, determinant:",
                              (r,v,m,k), 6, center(x,h+1,r,v,k), (L,M,R), num-den)
                        return False
                    old = best[5]
                    if old is None or num*old[1] < den*old[0]:
                        best[5] = (num,den,x,h+1,L,M,R)
        ratios = []
        for j in (2,5):
            item = best[j]
            if item is None:
                ratios.append(None)
            else:
                n,t = item[:2]
                g = gcd(n,t)
                ratios.append((n//g,t//g))
        print((r,v,m,k), "positive-endpoint triples by direction", counts,
              "min ratios (14,07)", ratios, flush=True)
        if k == 6:
            for j in (2,5):
                if best[j]:
                    n,t,x,h,L,M,R = best[j]
                    print("minimum direction, h, center, LMR:", j+1,h,
                          center(x,h,r,v,k),(L,M,R), flush=True)
    return True

for params in ((1,2,24),(3,0,24),(1,2,30),(3,0,30)):
    if not run(*params):
        break
```
