```python
from functools import lru_cache
from itertools import combinations
from sympy import divisors, primitive_root

# y' = y-t/2, z' = -z sends c=b(1-b) to c'=(b-1/2)^2-1/4.
# Scaling y' by a and z' by a^2 leaves just three delta classes: 0, 1, g.
def test(p, h, delta, g, cap):
    m = (p-1)//h
    C = [tuple(pow(g, i+m*j, p) for j in range(h)) for i in range(m)]
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    hp = [pow(w, h, p) for w in range(p)]
    tag = {k:i for i,k in enumerate(sorted(set(hp[1:])))}
    low = (1 << p)-1
    def bit(u, w):
        return 1 << (u if w == 0 else p+m*u+tag[hp[w]])
    def cost(mask):
        return (mask & low).bit_count() + h*(mask >> p).bit_count()

    c = [(b*b-delta) % p for b in range(p)]
    inner = []
    for S in C:
        s = S[0]
        row = []
        for b in range(p):
            mask = bit(b, c[b]*s % p)
            for t in S[1:]:
                mask |= bit(b, c[b]*(t+s) % p)
            row.append(mask)
        inner.append(row)

    @lru_cache(None)
    def cross(i,j,a,b):
        s = C[i][0]
        mask = 0
        for t in C[j]:
            v = inv[(t-s) % p]
            mask |= bit((b*t-a*s)*v % p, (c[b]*t*t-c[a]*s*s)*v % p)
        return mask

    best = cap+1
    cert = None
    def visit(B, mask, vals):
        nonlocal best, cert
        j = len(B)
        if j == m:
            P = sorted([(0,0,0)] + [(t,b*t % p,c[b]*t*t % p)
                                     for S,b in zip(C,B) for t in S])
            # All rows are differences from P(0). Fix the first nonzero row.
            x,y,z = P[1]
            for i,k in combinations(range(2,p),2):
                X,Y,T = P[i]
                a,b,d = P[k]
                det = (x*(Y*d-T*b)-y*(X*d-T*a)+z*(X*b-Y*a)) % p
                if det:
                    slopes = {((v-V)*inv[(u-U)%p] % p,(w-W)*inv[(u-U)%p] % p)
                              for (u,v,w),(U,V,W) in combinations(P,2)}
                    Z = {v for v,w in slopes if not w}
                    K = {(v,hp[w]) for v,w in slopes if w}
                    assert len(P) == p and len(slopes) == cost(mask) == len(Z)+h*len(K)
                    best = len(slopes)
                    cert = (B,(1,i,k,det),sorted(Z),sorted(K))
                    return
            return
        for b in vals:
            new = mask | inner[j][b]
            for i,a in enumerate(B):
                new |= cross(i,j,a,b)
            if cost(new) < best:
                visit(B+(b,), new, vals)

    # Rotate cosets and optionally negate every b, so b_0 is the least
    # among all b_i and -b_i, using standard nonnegative residues.
    for a in range((p+1)//2):
        visit((a,), inner[0][a], range(a,min(p,p-a+1)))
    cross.cache_clear()
    return best if cert else None, cert

for p in (5,7,11,13,17,19,23,29,31):
    g = int(primitive_root(p))
    for h in map(int,divisors(p-1)):
        m = (p-1)//h
        if m == 1 or (h == 1 and p > 11):
            continue
        full = m <= 4 or p <= 7 or (h >= 2 and p <= 13)
        cap = p*(p-1)//2 if full else p+2
        results = []
        for delta in (0,1,g):
            d,cert = test(p,h,delta,g,cap)
            results.append(d if d is not None else f">{cap}")
            if cert and (d <= p or (p <= 7 and h == 1)):
                print("witness p,h,g,delta,D,b,(rows,det),Z,K:",
                      p,h,g,delta,d,*cert,flush=True)
            if d is not None and d <= p:
                raise SystemExit
        print("p,h,index,g =", (p,h,m,g), "min D for delta=0,1,g:", *results,flush=True)
```
