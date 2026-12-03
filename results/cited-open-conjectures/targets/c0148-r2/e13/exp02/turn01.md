```python
from collections import Counter
from itertools import accumulate, combinations_with_replacement, islice
from math import comb, prod
from operator import add, sub

def strip_terms(m):
    a = m*m
    h, n = 2*a, a+2
    lam = (a-m, m, 2)
    for p in range(3):
        for rows in combinations_with_replacement(range(3), p):
            nu = tuple(x-rows.count(i) for i, x in enumerate(lam))
            if not (nu[0] >= nu[1] >= nu[2] >= 0):
                continue
            # Encode q^shift * product_r (1-q^r)^E[r].
            E = Counter()
            def qint(r, power=1):
                E[r] += power
                E[1] -= power

            shift = p*a-comb(p, 2) + sum(comb(x, 2) for x in nu)
            qint(n-2*p)
            for r in range(1, a-p):
                qint(r)
            for i in range(p):
                qint(h-a+i)
                qint(2-i)
            for i in range(2-p):
                qint(h+i)

            # Hook-content for s_{nu'}(1,q,...,q^{h-1}), indexed in nu.
            for i, x in enumerate(nu):
                for j in range(1, x+1):
                    E[h+i+1-j] += 1
                    hook = x-j+1 + sum(y >= j for y in nu[i+1:])
                    E[hook] -= 1

            cells = [(i, j) for i in range(3)
                     for j in range(nu[i]+1, lam[i]+1)]
            if p == 1:
                qint(h)
            elif p == 2:
                (i,j), (k,l) = cells
                if i == k:             # column after conjugation: e_2(Y)
                    shift += 1
                    qint(h)
                    qint(h-1)
                    qint(2, -1)
                elif j == l:           # row after conjugation: h_2(Y)
                    qint(h)
                    qint(h+1)
                    qint(2, -1)
                else:
                    qint(h, 2)
            yield p, shift, E

def times_binomial(v, r):
    if r < len(v):
        v[r:] = map(sub, islice(v, r, None), v)

def experiment(m):
    a = m*m
    D = 2*a*(a+4) + comb(a,2)+1 - (a+2)
    mid = D//2
    terms = list(strip_terms(m))
    lo = min(s for _,s,_ in terms)
    keys = sorted(set().union(*(E.keys() for _,_,E in terms)))
    common = {r:min(E[r] for _,_,E in terms) for r in keys}
    size = mid-lo+1
    base = [1]+[0]*(size-1)
    for r,e in common.items():
        for _ in range(e):
            times_binomial(base, r)
    for r,e in common.items():
        for _ in range(-e):
            if r == 1:
                base = list(accumulate(base))
            else:
                for j in range(min(r, size)):
                    base[j::r] = accumulate(base[j::r])

    N = [[0]*size for _ in range(3)]
    masses = [0]*3
    for p,s,E in terms:
        assert sum(E.values()) == 0
        assert 2*s + sum(r*e for r,e in E.items()) == D
        mass, rem = divmod(prod(r**e for r,e in E.items() if e>0),
                           prod(r**(-e) for r,e in E.items() if e<0))
        assert rem == 0
        masses[p] += mass
        off = s-lo
        if off >= size:
            continue
        v = base[:size-off]
        for r in keys:
            for _ in range(E[r]-common[r]):
                times_binomial(v, r)
        N[p][off:] = map(add, islice(N[p], off, None), v)

    for p,v in enumerate(N):
        assert min(v) >= 0
        assert 2*sum(v) - (v[-1] if D%2 == 0 else 0) == masses[p]

    pos = neg = 0
    first = None
    for i,(u,v,w) in enumerate(zip(*N)):
        c = u-v+w
        mult = 1 if 2*(lo+i) == D else 2
        if c > 0:
            pos += mult
            if first is None:
                first = lo+i
        elif c < 0:
            if neg == 0:
                print("COUNTEREXAMPLE", dict(mu=(a,2), h=2*a, lam=(a-m,m,2),
                      d=lo+i, N=(u,v,w), coefficient=c), flush=True)
            neg += mult
    print("m,D,first_positive,full_grid_(positive,zero,negative):",
          m, D, first, (pos, D+1-pos-neg, neg))
    samples = []
    for twice_z in (0,-1,-2,-4):
        d = (D+twice_z*m**3)//2
        u,v,w = (t[d-lo] if lo <= d <= mid else 0 for t in N)
        c = u-v+w
        samples.append((twice_z,d,10**6*a*c//u if u else None))
        if m == 3:
            print("exact (2z,d,N0,N1,N2,margin):", twice_z,d,u,v,w,c)
    print("(2z,d,floor(10^6*a*margin/N0)):", samples, flush=True)

for m in range(3,15):
    experiment(m)
```
