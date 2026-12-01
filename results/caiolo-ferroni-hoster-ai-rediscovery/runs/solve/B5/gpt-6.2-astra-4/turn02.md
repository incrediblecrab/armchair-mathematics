```python
from pathlib import Path
import tempfile
p = Path(tempfile.mkdtemp(prefix="cfh_")) / "ranksearch.py"
p.write_text(r'''
from functools import lru_cache as cache0
from math import comb
from itertools import product
from collections import Counter
import numpy as np
cache=cache0(None)
def geom(r,q=1):
    if r<2: q=1
    return ('g',r,q)
def trunc(m,k):
    if k>=rk(m): return m
    if k<=1: return geom(k)
    if m[0]=='t': return trunc(m[1],k)
    return ('t',m,k)
def direct(*ms):
    parts=[s for m in ms for s in (m[1] if m[0]=='d' else (m,)) if rk(s)]
    b=sum(rk(s) for s in parts if s[0]=='g' and s[2]==1)
    parts=[s for s in parts if not(s[0]=='g' and s[2]==1)]
    if b: parts.append(geom(b))
    if not parts: return geom(0)
    if len(parts)==1: return parts[0]
    return ('d',tuple(sorted(parts)))
@cache
def rk(m):
    if m[0]=='g': return m[1]
    if m[0]=='t': return m[2]
    return sum(map(rk,m[1]))
@cache
def gauss(n,k,q):
    if q==1: return comb(n,k)
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
@cache
def flats(m):
    # records (restriction to flat, contraction by flat, multiplicity)
    r=rk(m)
    if m[0]=='g':
        q=m[2]
        return tuple((geom(i,q),geom(r-i,q),gauss(r,i,q)) for i in range(r+1))
    if m[0]=='t':
        return tuple((a,trunc(b,r-rk(a)),n) for a,b,n in flats(m[1]) if rk(a)<r)+((m,geom(0),1),)
    out=Counter()
    for fs in product(*(flats(s) for s in m[1])):
        a,b,n=zip(*fs)
        from math import prod
        out[direct(*a),direct(*b)]+=prod(n)
    return tuple((a,b,n) for (a,b),n in out.items())
@cache
def mob(m):
    r=rk(m)
    if m[0]=='g': return m[2]**comb(r,2)
    if m[0]=='d':
        from math import prod
        return prod(map(mob,m[1]))
    return -sum((-1)**(r-rk(a))*n*mob(a) for a,b,n in flats(m) if rk(a)<r)
@cache
def qgamma(r):
    # gamma of 1+x+...+x^(r-1)
    return tuple((-1)**j*comb(r-1-j,j) for j in range((r-1)//2+1))
@cache
def gamma(m):
    r=rk(m)
    if r<=1: return (1,)
    out=[v*mob(m) for v in qgamma(r)]
    for a,b,n in flats(m):
        d=r-rk(a)
        if rk(a)==0 or d<2: continue
        f=n*mob(b)
        for i,v in enumerate(gamma(a)):
            for j,w in enumerate(qgamma(d-1)):
                out[i+j+1]+=f*v*w
    return tuple(out)
def suspect(g):
    if len(g)<3: return False
    # scale to constant and leading coefficients both 1
    from math import log,exp
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    cs=[exp(log(a)-log(g[0])+i*scale) for i,a in enumerate(g)]
    roots=np.roots(cs[::-1])
    return max(abs(z.imag)/(1+abs(z.real)) for z in roots)>1e-6
''')
exec(p.read_text())
ct=0
for r in range(5,15):
    for q in (2,3,11,101):
        for d in (r//2,r-2,r,r+3):
            for e in (1,3,6,r,2*r):
                m=trunc(direct(geom(d,q),geom(e)),r)
                g=gamma(m)
                if suspect(g): print("candidate",m,g);break
                ct+=1
print(p,ct,"cases; U(3,4) gamma",gamma(trunc(geom(4),3)))
```
