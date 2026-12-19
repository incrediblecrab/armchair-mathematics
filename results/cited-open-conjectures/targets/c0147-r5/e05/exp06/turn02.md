```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations, product

def check(mu, lam, known_middle):
    n, r = sum(mu), len(mu)
    cells = [(w-j, sum(v >= j for v in mu[i+1:]))
             for i, w in enumerate(mu) for j in range(1, w+1)]
    D = sum(a+2*l+1 for a,l in cells)
    L = D//2 if n == 36 else D
    one = (1,) + (0,)*L
    zero = (0,)*(L+1)

    def apply(f, factors):
        g = list(f)
        for e, v in factors.items():
            assert e > 0
            for _ in range(max(v,0)):
                for d in range(L,e-1,-1):
                    g[d] -= g[d-e]
            for _ in range(max(-v,0)):
                for d in range(e,L+1):
                    g[d] += g[d-e]
        return g

    def admissible(shape, wt):
        return len(shape) <= len(wt) and all(x >= y for x,y in
            zip(accumulate(shape+(0,)*(len(wt)-len(shape))), accumulate(wt)))

    @cache
    def strips(shape, removed):
        h = len(shape)
        out = []
        for losses in product(*(range(1+min(removed, w-(shape[i+1] if i+1<h else 0)))
                                for i,w in enumerate(shape))):
            if sum(losses) != removed:
                continue
            nu = tuple(w-v for w,v in zip(shape,losses))
            cols = {j for i in range(h) for j in range(nu[i]+1,shape[i]+1)}
            f = Counter()
            # Horizontal-strip psi: b_nu(c)/b_shape(c) on R minus C.
            for i,loss in enumerate(losses):
                if loss:
                    for j in range(1,nu[i]+1):
                        if j not in cols:
                            for rho,sgn in ((nu,1),(shape,-1)):
                                a = rho[i]-j
                                leg = sum(w >= j for w in rho[i+1:])
                                f[a+2*leg+2] += sgn
                                f[a+2*leg+1] -= sgn
            out.append((tuple(v for v in nu if v),f))
        return out

    @cache
    def weight(shape,wt):
        assert sum(shape) == sum(wt)
        if shape == wt:
            return one
        if not admissible(shape,wt):
            return zero
        g = [0]*(L+1)
        for nu,f in strips(shape,wt[-1]):
            if admissible(nu,wt[:-1]):
                t = apply(weight(nu,wt[:-1]),f)
                for d,v in enumerate(t):
                    g[d] += v
        return tuple(g)

    # Direct [x^(lambda+delta)] det(x_i^delta_j) P_mu(x), in len(lambda) variables.
    delta = tuple(reversed(range(len(lam))))
    coeff = Counter()
    for p in permutations(delta):
        wt = [a+b-c for a,b,c in zip(lam,delta,p)]
        if min(wt) < 0:
            continue
        sgn = (-1)**sum(p[i]<p[j] for i in range(len(p)) for j in range(i+1,len(p)))
        coeff[tuple(sorted(filter(None,wt),reverse=True))] += sgn
    direct = [0]*(L+1)
    for wt,v in coeff.items():
        if v:
            for d,c in enumerate(weight(mu,wt)):
                direct[d] += v*c
    cell = Counter(a+2*l+2 for a,l in cells)
    cell[1] -= n
    direct = apply(direct,cell)

    # Paired-alternant extraction in r variables, not len(lambda) variables.
    def pairings(E):
        if not E:
            yield (),1
        for j in range(1,len(E)):
            for ps,s in pairings(E[1:j]+E[j+1:]):
                yield ((E[0],E[j]),)+ps, s*(-1)**(j-1)

    E = tuple(a+2*r-1-i for i,a in enumerate(lam+(0,)*(2*r-len(lam))))
    paired = [0]*(L+1)
    survivors = 0
    for ps,s in pairings(E):
        wt = tuple(sorted((a+b-(2*r-1) for a,b in ps),reverse=True))
        if min(wt)<0 or not admissible(mu,wt):
            continue
        survivors += 1
        shift = sum(b for a,b in ps)-r*(r-1)//2
        f = Counter(a-b for a,b in ps)
        f[1] -= r
        g = apply(weight(mu,tuple(v for v in wt if v)),f)
        for d in range(shift,L+1):
            paired[d] += s*g[d-shift]
    fac = Counter(a+2*l+1 for a,l in cells)
    fac[1] -= n
    for j in range(r):
        for i in range(j):
            u = mu[i]-mu[j]+2*(j-i)
            fac[u-1] += 1
            fac[u+1] -= 1
    paired = apply(paired,fac)

    assert direct == paired, next(((i,x,y) for i,(x,y) in enumerate(zip(direct,paired)) if x!=y),None)
    assert direct[D//2] == known_middle
    nz = [d for d,c in enumerate(direct) if c]
    print(mu,lam,"matchings",survivors,"agreement in degrees", (0,L),
          "first five occupied coefficients",direct[nz[0]:nz[0]+5],
          "middle",direct[D//2],"negative",sum(c<0 for c in direct),flush=True)

for args in [
    ((7,6,3,2),(4,4,3,3,3,1),48765926204),
    ((7,6,5,2),(5,5,4,4,2),6470773052631),
    ((8,6,4,3),(5,4,3,3,3,3),11803958056750),
    ((16,15,5),(14,10,8,4),8059086394234418168799686519453)
]:
    check(*args)
```
