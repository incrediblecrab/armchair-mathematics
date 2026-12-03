```python
from collections import defaultdict
from functools import lru_cache
from itertools import product

@lru_cache(None)
def straighten(b):
    if len(set(b)) != len(b):
        return None, 0
    v = len(b)
    sign = (-1) ** sum(b[i] < b[j] for j in range(v) for i in range(j))
    return tuple(x - (v-1-i) for i, x in enumerate(sorted(b, reverse=True))), sign

def act(vec, weights):
    # Multiply an alternant by a symmetric Laurent polynomial, then straighten.
    res = defaultdict(int)
    for a, c in vec.items():
        b = tuple(x + len(a)-1-i for i, x in enumerate(a))
        for w, t in weights.items():
            z, s = straighten(tuple(x+y for x, y in zip(b, w)))
            if s and z[-1] >= 0:
                res[z] += s*c*t
    return {a:c for a,c in res.items() if c}

def near(top, budget):
    layer = {top}
    out = []
    for d in range(budget+1):
        out.extend((a,d) for a in sorted(layer))
        layer = {a[:i]+(x-1,)+a[i+1:]
                 for a in layer for i,x in enumerate(a)
                 if x > (a[i+1] if i+1 < len(a) else 0)}
    return out

def schur_layers(lam, v, k, B):
    # s_lam[Y+qY+...] by successive skew-Schur branching.
    # After the first alphabet at least L boxes remain. Each later
    # nonfinal boundary charges one additional q per remaining box.
    @lru_cache(None)
    def skew(o, a, r):
        if o == a:
            return {(0,)*r:1}
        if any(o[i+r] > a[i] for i in range(len(o)-r)):
            return {}
        size = sum(o)-sum(a)
        if r == 1:
            return {(size,):1}
        res = defaultdict(int)
        # o/p is the horizontal strip occupied by letter r.
        ranges = [range(max(a[i], (o+(0,))[i+1]),
                        1+min(o[i], a[i-r+1] if i >= r-1 else o[i]))
                  for i in range(len(o))]
        for p in product(*ranges):
            last = sum(o)-sum(p)
            for w,c in skew(p,a,r-1).items():
                res[w+(last,)] += c
        return dict(res)

    head = lam[:v] + (0,)*(len(lam)-v)
    states = {(a,d):{a[:v]:1} for a,d in near(head,B)}
    choices = near(lam,B)
    for j in range(1,k):
        nxt = defaultdict(lambda: defaultdict(int))
        for (a,e), vec in states.items():
            for o,d in ([(lam,0)] if j == k-1 else choices):
                if e+d > B or any(x>y for x,y in zip(a,o)):
                    continue
                w = skew(o,a,v)
                if not w:
                    continue
                z = nxt[o,e+d]
                for b,c in (vec if a == o else act(vec,w)).items():
                    z[b] += c
        states = nxt
    layers = [states.get((lam,d),{}) for d in range(B+1)]
    assert all(c >= 0 for layer in layers for c in layer.values())
    skew.cache_clear()
    return layers

def gram_kernel(v,k,B):
    # Relative to the Schur-orthonormal Weyl inner product, Eq. (80)
    # supplies precisely the factors with r >= 1.
    zero = (0,)*v
    G = [defaultdict(int) for _ in range(B+1)]
    G[0][zero] = 1
    for r in range(1,min(B+1,k)):
        for i in range(v):
            for j in range(v):
                if i == j:
                    continue
                for d in range(B,r-1,-1):
                    for w,c in G[d-r].items():
                        p = list(w)
                        p[i] += 1
                        p[j] -= 1
                        G[d][tuple(p)] -= c
    return [{w:c for w,c in g.items() if c} for g in G]

def projection(mu, k, F, B):
    G = gram_kernel(len(mu),k,B)
    # Solve (G D)|_{lex <= mu} = s_mu on the lower Schur span.
    # By triangularity and orthogonality D is P_mu divided by its
    # finite-variable squared norm. W=G D extracts the P_mu coordinate.
    D = [{mu:1}]
    W = [{mu:1}]
    for d in range(1,B+1):
        u = defaultdict(int)
        for r in range(1,d+1):
            for a,c in act(D[d-r],G[r]).items():
                u[a] += c
        D.append({a:-c for a,c in u.items() if c and a <= mu})
        W.append({a:c for a,c in u.items() if c and a > mu})
    pieces = [[sum(c*W[r].get(a,0) for a,c in F[d-r].items())
               for r in range(d+1)] for d in range(B+1)]
    coord = list(map(sum,pieces))
    H = [1]+[0]*B
    for i,row in enumerate(mu):
        for j in range(1,row+1):
            h = row-j+1 + k*sum(x>=j for x in mu[i+1:])
            H = [sum(H[max(0,d-h+1):d+1]) for d in range(B+1)]
    normalized = [sum(H[i]*coord[d-i] for i in range(d+1)) for d in range(B+1)]
    return pieces, coord, normalized

cases = []
for m in range(3,13):
    cases.append(("A",m,2,(5*m-2,2*m+1,2*m+1),(4*m,2*m,2*m,m),8))
for m in (4,5,6):
    for k in (3,4,5):
        cases.append(("B",m,k,(2*m-1,2*m-1,m+1,m+1),(m,)*6,6))

controls = {}
for family,m,k,mu,lam,_ in cases:
    assert sum(mu) == sum(lam)
    F = schur_layers(lam,len(mu),k,1)
    pieces,raw,out = projection(mu,k,F,1)
    controls[family,m,k] = out
    print("control",family,m,k,"offset 0,1 contributions:",pieces,"normalized:",out,flush=True)
assert all(out == [0,0] for out in controls.values()), "zero controls failed"

for family,m,k,mu,lam,B in cases:
    F = schur_layers(lam,len(mu),k,B)
    pieces,raw,out = projection(mu,k,F,B)
    assert out[:2] == controls[family,m,k]
    print(family,m,k,"shift",sum(lam[len(mu):]),"raw",raw,"normalized",out,flush=True)
```
