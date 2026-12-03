```python
from itertools import product, combinations
from fractions import Fraction as F
from math import comb

def inspect(n):
    N = (1, 1, 1, n-3)
    den = 2**(n+1)
    m = (n+1)//2
    c = [0]*(n+3)
    for j in range(m+1):
        c[2*j+1], rem = divmod((-1)**j * comb(2*m,m)*comb(m,j), comb(2*m,2*j))
        assert not rem
    rows = list(product(*(range(v+1) for v in N)))
    for e,h in product((-1,1), repeat=2):
        def coeff(k):
            s = sum(k)
            return (c[s] + e*c[s+N[1]+N[3]-2*(k[1]+k[3])+1]
                    + h*c[s+N[2]+N[3]-2*(k[2]+k[3])+1]
                    + e*h*c[s+N[1]+N[2]-2*(k[1]+k[2])+2])
        A = [F(abs(coeff(tuple(int(i==j) for j in range(4)))),den) for i in range(4)]
        support = [k for k in rows if coeff(k)]
        # For a fixed three-bit pattern only its largest supported fourth
        # component matters: increasing an inclusion probability lowers energy.
        frontier = [k for k in support if not any(
            t != k and all(a<=b for a,b in zip(k,t)) for t in support)]
        def E(mix):
            q = [sum(F(k[i],len(mix)*N[i]) for k in mix) for i in range(4)]
            if any(a and not p for a,p in zip(A,q)):
                return None
            return sum(N[i]*a*a/p for i,(a,p) in enumerate(zip(A,q)) if a)
        cert = None
        for size in range(1,len(frontier)+1):
            good = [(v, mix) for mix in combinations(frontier,size)
                    if (v := E(mix)) is not None and v<=1]
            if good:
                cert = min(good)
                break
        # Independent direct integer Walsh check on every mask of this profile.
        groups = [1,2,4, (1<<n)-8]
        maskA,maskB = groups[1]|groups[3], groups[2]|groups[3]
        w = [1 if n-2*x.bit_count() + e*(-1)**((x&maskA).bit_count()%2)
                     + h*(-1)**((x&maskB).bit_count()%2)>0 else -1
             for x in range(1<<n)]
        for i in range(n):
            t = 1<<i
            for b in range(0,len(w),2*t):
                for j in range(b,b+t):
                    w[j],w[j+t] = w[j]+w[j+t],w[j]-w[j+t]
        assert all(2*v == coeff(tuple((s&g).bit_count() for g in groups))
                   for s,v in enumerate(w))
        print(n,(e,h),"A",A,"frontier",frontier,"certificate",cert)
        assert cert is not None

for n in (11,13,15):
    inspect(n)
```
