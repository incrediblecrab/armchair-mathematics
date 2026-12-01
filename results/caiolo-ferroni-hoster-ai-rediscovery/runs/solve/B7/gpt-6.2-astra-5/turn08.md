```python
# Glue full projective geometries along a common projective flat. A flat is a
# tuple of subspaces whose intersections with the common subspace are equal.
# Truncation then allows us to vary the top independently of the component ranks.
from functools import lru_cache
from collections import Counter
from itertools import product
from math import comb
import random,time,numpy as np,sympy as sp
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def star(k,arms):
    arms=tuple(sorted((b,q) for b,q in arms if b))
    if not arms:return (0,()) if not k else (0,((k,2),))
    if len(arms)==1:
        b,q=arms[0];return (0,((b+k,q),))
    return k,arms
@C
def flats(m):
    k,arms=m
    if not arms:return {m:1}
    q=arms[0][1]
    v=Counter()
    for t in range(k+1):
        for js in product(*(range(b+1) for b,_ in arms)):
            # Use common q for a nontrivial core of rank >=2.
            f=star(t,zip(js,(p for _,p in arms)))
            if t and not any(js):f=star(0,[(t,q)])
            c=gb(k,t,q)
            for (b,p),j in zip(arms,js):c*=gb(b,j,p)*p**((k-t)*j)
            v[f]+=c
    return v
def rank(m):return m[0]+sum(b for b,_ in m[1])
@C
def fh(r,m):
    if not r:return (1,),(1,)
    rows=[[0]*(j+1) for j in range(r)]
    for u,n in flats(m).items():
        j=rank(u)
        if j<r:
            for i,a in enumerate(fh(j,u)[0]):rows[j][i]+=n*a
    f=[0]*(r+1);h=[0]*r
    for j,row in enumerate(rows):
        s=(-1)**(r-j+1)
        for i,c in enumerate(row):
            for l in range(i,i+r-j):h[l]+=s*c;f[l]+=s*c
            f[i+r-j]+=s*c
    return tuple(f),tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return g
def check(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    d=len(g)-1;a=[v*g[0]**i*g[1]**(d-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True
    poly=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in poly.sqf_list()[1])
rng=random.Random(2369172);start=time.monotonic();count=0
for it in range(6000):
    k=rng.choice((0,1,1,2,3,4,5,6));q=rng.choice((2,3,7,31,257,1009))
    b=rng.randint(max(2,5-k),18-k)
    blocks=[]
    while b and len(blocks)<4:
        j=rng.randint(1,b) if blocks or b==1 else rng.randint(1,b-1)
        blocks.append((j,q if k>=2 else rng.choice((2,3,7,31,257,1009))))
        b-=j
    if b:blocks.append((b,q))
    m=star(k,blocks)
    for r in {rank(m),rng.randint(5,rank(m))}:
        h=fh(r,m)[1];g=gamma(h);count+=1
        if not check(g):
            print("EXACT FAILURE: core/arms, truncation rank",m,r,"H",h,"gamma",g);raise SystemExit
    if it%20==19:fh.cache_clear();flats.cache_clear()
    if time.monotonic()-start>110:break
print("exactly checked",count,"projective amalgams/truncations")
```
