```python
from collections import Counter
from math import comb
import sympy as sp

def binary_flats(cols):
    zero = frozenset([0])
    todo, seen = [zero], {zero}
    for W in todo:
        for v in cols:
            if v not in W:
                U = W.union(w ^ v for w in W)
                if U not in seen:
                    seen.add(U)
                    todo.append(U)
    return sorted(((len(W).bit_length()-1,
                    sum(1 << i for i,v in enumerate(cols) if v in W), W)
                   for W in todo), key=lambda a: (a[0], a[1]))

def spike_census(s):
    cols = [1 << i for i in range(s)]
    cols += [((1 << s)-1) ^ v for v in cols]
    flats = binary_flats(cols)
    masks, types, keys = [], [], {}
    for r,m,W in flats:
        trace = tuple(v for v in (3,6,5) if v in W)
        bad = tuple(v for v in (3,6,5)
                    if any(c not in W and (c ^ v) in W for c in cols))
        hist = Counter(t for n,t in zip(masks,types) if n & m == n)
        k = (r,trace,bad,tuple(sorted(hist.items())))
        types.append(keys.setdefault(k,len(keys)))
        masks.append(m)
    print("spike",s,"flats",len(flats),"containment types",len(keys),
          "types by rank",sorted(Counter(k[0] for k in keys).items()))

for s in (4,5,6):
    spike_census(s)

def sturm(g):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    seq = p.sturm()
    def variations(signs):
        v = [s for s in signs if s]
        return sum(a != b for a,b in zip(v,v[1:]))
    return (p.gcd(p.diff()).degree(),
            variations([sp.sign(h.LC())*(-1)**h.degree() for h in seq]),
            variations([sp.sign(h.eval(0)) for h in seq]))

def benchmark():
    d,s = 3,4
    cols = list(range(4,1<<d))
    for block in (0,1):
        a = d+block*(s-2)
        b = 1<<a
        e = [b^2^1,b^2,b] + [1<<(a+i-2) for i in range(3,s)]
        tip = 0
        for v in e: tip ^= v
        cols += e+[v^tip for v in e]
    flats = binary_flats(cols)
    ranks = [r for r,m,W in flats]
    masks = [m for r,m,W in flats]
    R = ranks[-1]
    print("q=2,d=3,s=4,overlap=3: rank counts",
          [ranks.count(i) for i in range(R+1)])
    F,flags = [],[]
    def lower_sums(indices):
        polys,chains = {},Counter()
        for j in indices:
            k = ranks[j]
            a = polys.setdefault(k,[0]*(k+1))
            for i,v in enumerate(F[j]): a[i] += v
            chains.update(flags[j])
        return polys,chains
    def augment(r,polys):
        f = [0]*(r+1)
        for k,a in polys.items():
            p = r-k
            sign = -(-1)**p
            for i,v in enumerate(a):
                for b in range(i,i+p+1):
                    f[b] += sign*v
        return f
    for i,(r,m,W) in enumerate(flats):
        if not r:
            F.append([1]); flags.append({0:1}); continue
        sums,chains = lower_sums(j for j in range(i) if masks[j] & m == masks[j])
        F.append(augment(r,sums))
        flags.append({S | (1<<(r-1)):v for S,v in chains.items()})
    for r in range(6,R+1):
        sums,alpha = lower_sums(j for j,k in enumerate(ranks) if k<r)
        h = augment(r,sums)
        for k,a in sums.items():
            for i,v in enumerate(a):
                h[i+r-k] += (-1)**(r-k)*v
        assert h.pop()==0 and h==h[::-1]
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
        n = 1<<(r-1)
        beta = [alpha[S] for S in range(n)]
        for bit in (1<<j for j in range(r-1)):
            for S in range(n):
                if S & bit: beta[S] -= beta[S^bit]
        independent = [0]*len(g)
        for S in range(n//2):
            if not (S & (S<<1)):
                independent[S.bit_count()] += beta[(n-1)^S]
        assert independent == g
        print("r",r,"H*",h,"G",g,"gcd degree,V(-inf),V(0)",sturm(g),
              "independent flags agree")
benchmark()
```
