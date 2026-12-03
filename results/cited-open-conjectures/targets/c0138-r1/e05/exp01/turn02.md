```python
from math import gcd, isqrt
from itertools import product

# Search the order Z[h,alpha], h=(1+sqrt(k))/2, for a relative norm-one
# unit independent of the quadratic unit. Reduction only discovers candidates;
# the relative norm and the nontriviality of every unit are checked exactly.
def units(k, limit=500):
    m = (k-1)//4
    def mul(x, y):
        a,b = x
        c,d = y
        return (a*c + m*b*d, a*d+b*c+b*d)
    def rel(v):
        a,b,c,d = v
        i,j = mul((a,b),(a,b))
        l,r = mul((-1,2),mul((c,d),(c,d)))
        return i-l, j-r

    bits = 2*limit + 240
    S = 1 << bits
    root = isqrt(isqrt(k*S**4))
    h = (S+isqrt(k*S*S))//2
    hc = S-h
    hr, hcr = h*root//S, hc*root//S
    E = [(S,h,root,hr), (S,h,-root,-hr), (S,hc,0,0), (0,0,root,hcr)]
    basis = [[int(i==j) for j in range(4)] for i in range(4)]
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def gs(rows):
        orth, norms, mus = [], [], []
        for v in rows:
            w = v.copy()
            mu = []
            for u, nu in zip(orth,norms):
                t = dot(v,u)/nu
                mu.append(t)
                w = [a-t*b for a,b in zip(w,u)]
            orth.append(w)
            norms.append(dot(w,w))
            mus.append(mu)
        return norms,mus

    quad = None
    for b in range(1,1000):
        for sign in (-1,1):
            t = k*b*b + 4*sign
            a = isqrt(t)
            if a*a == t and (a-b)%2 == 0:
                quad = ((a-b)//2,b)
                break
        if quad:
            break
    assert quad and quad[0]**2+quad[0]*quad[1]-m*quad[1]**2 in (-1,1)
    for n in range(limit+1):
        den = [S << n, S >> n, S, S]
        def embed(v):
            return [dot(e,v)/t for e,t in zip(E,den)]
        rows = [embed(v) for v in basis]
        i = 1
        while i < 4:
            for j in range(i-1,-1,-1):
                _, mu = gs(rows)
                t = round(mu[i][j])
                if t:
                    basis[i] = [a-t*b for a,b in zip(basis[i],basis[j])]
                    rows[i] = embed(basis[i])
            nu,mu = gs(rows)
            if nu[i] >= (0.75-mu[i][i-1]**2)*nu[i-1]:
                i += 1
            else:
                basis[i],basis[i-1] = basis[i-1],basis[i]
                rows[i],rows[i-1] = rows[i-1],rows[i]
                i = max(1,i-1)

        for co in product((-1,0,1),repeat=4):
            v = tuple(dot(co,col) for col in zip(*basis))
            if v[2:] == (0,0) or rel(v) != (1,0):
                continue
            if dot(E[0],v) <= S:
                continue
            print("UNITS", k, "quadratic", quad, "relative", v,
                  "relative_norm", rel(v), "found_at_binary_scale", n, flush=True)
            return
    print("NO_RELATIVE_UNIT_FOUND", k, "through scale", limit, flush=True)

for k in (13,29,61,109):
    units(k)
```
