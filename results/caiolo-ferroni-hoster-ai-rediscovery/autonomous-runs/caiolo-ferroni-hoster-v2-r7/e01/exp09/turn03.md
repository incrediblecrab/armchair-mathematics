```python
from itertools import product
from math import comb, prod
from fractions import Fraction

def direct(r, c, separators):
    # Z_q[A,B] = number of B above one A, times q^(rank(B)-rank(A)).
    # Definitions 2.4, 2.8, 3.1 give (x Z_{-x} - Z_{-1}) H* = (x-1) Z_{-x}.
    f = [0 if not J else c if J.bit_count()==1 else
         r-1 if J.bit_count()==2 and J!=12 else r for J in range(16)]
    assert all(f[I] <= f[I|J] and f[I]+f[J] >= f[I|J]+f[I&J]
               for I,J in product(range(16), repeat=2))
    R = {a:min(f[J]+sum(v for i,v in enumerate(a) if not J&(1<<i))
               for J in range(16)) for a in product(range(c+1),repeat=4)}
    flat = sorted((a for a in R if all(R[a[:i]+(v+1,)+a[i+1:]]>R[a]
                  for i,v in enumerate(a) if v<c)),key=R.get)
    assert flat[0]==(0,)*4 and flat[-1]==(c,)*4
    proper = flat[:-1]
    edges = [[] for a in proper]
    for j,b in enumerate(proper):
        for i,a in enumerate(proper[:j]):
            if all(u<=v for u,v in zip(a,b)):
                s = R[b]-R[a]
                assert s>0
                factors = tuple((k,u,v-u) for k,(u,v) in enumerate(zip(a,b)) if u<v<c)
                edges[i].append((j,s,factors))
    def compute(n):
        weights = {(k,u,h):comb(n[k]-u,h) for k in range(4)
                   for u in range(c) for h in range(1,c-u)}
        cache = {}
        for i in reversed(range(len(proper))):
            d = r-R[proper[i]]
            p = [(-1)**(d+1)]*d
            for j,s,key in edges[i]:
                w = (-1)**(s+1)*prod(weights[z] for z in key)
                for k,v in enumerate(cache[j,s]):
                    p[k] += w*v
            assert p==p[::-1]
            prefix = [0]
            for v in p:
                prefix.append(prefix[-1]+v)
            for s in range(1,r-d+1):
                cache[i,s] = tuple(prefix[min(d,k+1)]-prefix[max(0,k-s)] for k in range(d+s))
        g = []
        for j in range((r-1)//2+1):
            g.append(p[j]-sum(v*comb(r-1-2*h,j-h) for h,v in enumerate(g)))
        return tuple(g)
    # Along each flag the binomial transition factors in a coordinate telescope
    # to a constant times binom(n_i,last partial size), of degree at most c-1.
    grid = product(range(c),repeat=4)
    table = {e:compute(tuple(c+v for v in e)) for e in grid}
    base = table[(0,)*4]
    for k in range(4):
        old = table
        table = {}
        for e in old:
            rows = [(comb(e[k],j)*(-1)**(e[k]-j),old[e[:k]+(j,)+e[k+1:]])
                    for j in range(e[k]+1)]
            table[e] = tuple(sum(w*p[h] for w,p in rows) for h in range(len(base)))
    test = (c+31,c+3,c+123,c+8)
    chk = tuple(sum(prod(comb(n-c,v) for n,v in zip(test,e))*p[k]
                    for e,p in table.items()) for k in range(len(base)))
    assert chk==compute(test)
    rows = [p for p in table.values() if any(p)]
    print("r,c",r,c,"direct grid size",c**4,"nonzero Newton rows",len(rows),
          "base gamma",base,flush=True)
    print("constant entries of nonzero rows: min/max",min(p[0] for p in rows),
          max(p[0] for p in rows))
    assert all(p[0]>0 for p in rows)
    # Each ratio for the entire matroid is a weighted average of these ratios.
    for j,t in enumerate(separators,1):
        values = [sum(v*t**k for k,v in enumerate(p))/p[0] for p in rows]
        print("t",t,"min/max G(t)/G(0) across rows:",min(values),max(values))
        assert all((-1)**j*v>0 for v in values)
    ratios = [Fraction(p[-1],p[0]) for p in rows]
    print("min/max leading/constant:",min(ratios),max(ratios),flush=True)
    if r==6:
        bmin = min(Fraction(p[1],p[0]) for p in rows)
        print("all sizes: B/A >=",bmin,"C/A <=",max(ratios),
              "so discriminant/A^2 >=",bmin*bmin-4*max(ratios))

for r,c,den in [(6,3,(16,)),(7,4,(32,4)),(8,4,(64,4))]:
    direct(r,c,[Fraction(-1,n) for n in den])
```
