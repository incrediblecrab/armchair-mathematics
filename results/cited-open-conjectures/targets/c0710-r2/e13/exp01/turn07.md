```python
from itertools import combinations
from math import gcd, isqrt, prod
from collections import Counter
from sympy import factorint

def square_indices(a, q):
    return tuple(i for i in range(70) if (s := a + i*q) >= 0 and isqrt(s)**2 == s)

print("benchmark:", square_indices(1, 24))
examples = [
    (16785161094038481, 3305866086723200, 1, 32),
    (33028595196601, 41603007395040, 33, 88),
]
for a, q, lo, hi in examples:
    ix = square_indices(a, q)
    roots = tuple(isqrt(a+i*q) for i in ix)
    f = factorint(q)
    b = 2 if q % 2 == 0 else 1
    weights = sorted(v for p,e in f.items()
                     if (v := int(p**(max(0,e-2) if p==2 else e))) > 1)
    w, P = weights[-1], prod(weights)
    k, rem = divmod(b*b*P, q)
    assert not rem and len(f) == 11 and len(roots) == 4 and ix[0] == 0
    print("a,q; step factorization; roots; indices:", a, q, f, roots, ix)

    # Invert reconstruction on the actual roots, independently of divisor generation.
    rows = set()
    for x,y in combinations(roots,2):
        D = y-x
        if D % (b*w): continue
        disc = [v for v in weights if D % (b*v)]
        C = prod(v for v in weights[:-1] if v not in disc)
        n, rem = divmod(D, b*w*C)
        assert not rem
        for size in range(min(2,len(disc))+1):
            for omit in combinations(disc,size):
                t = prod(omit)
                if not lo <= t <= hi or t > w: continue
                kept = sorted(set(disc)-set(omit))
                if len(disc)>5: continue
                if size==1 and not (
                    (len(kept)==3 and kept[0]>=t) or
                    (len(kept)==4 and kept[0]*kept[1]>=t)
                ): continue
                if size==2 and not (
                    len(kept)==3 and kept[0]>=max(omit) and kept[-1]>=t
                ): continue
                A = prod(kept)
                l, rem = divmod(x+y,b*A*t)
                if rem: continue
                h = (y*y-x*x)//q
                assert h==k*n*l
                u,v = sorted(set(roots)-{x,y})
                g = (v*v-u*u)//q
                for z in (v-u,v+u):
                    m,rem = divmod(z,b*w*A)
                    if rem: continue
                    J=k*m*n*w
                    if J>138*t or t*g==J or t*l==m*w: continue
                    assert gcd(n,A*t)==gcd(l,w*C)==1
                    assert (t*t*g*g-J*J)%A == 0
                    assert m*m*((t*l)**2-(m*w)**2)%C == 0
                    assert z*(v+u if z==v-u else v-u)==g*q
                    d=gcd(g,k*m)
                    G,M=g//d,k*m//d
                    keyA=A*M*pow(G,-1,w)%w
                    keyC=C*pow(l,-1,w)%w
                    assert min(keyA,w-keyA)==min(keyC,w-keyC)
                    rows.add((t,w,A,C,m,n,g,h))
    print("recovered sieve rows (t,w,A,C,m,n,g,h):", sorted(rows))
    hist=Counter()
    for j in range(70-ix[-1]):
        actual = square_indices(a-j*q,q)
        assert actual == tuple(i+j for i in ix)
        hist[len(actual)]+=1
    print("verified starts a-j*q, 0 <= j <=",69-ix[-1],
          "; distinct-window square counts:",dict(hist),
          "; windows with recovered-row multiplicity:",len(rows)*sum(hist.values()))
```
