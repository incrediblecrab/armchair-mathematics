```python
# Search elementary split matroids and their duals. A block B of size b
# imposes |I & B|<=s in addition to |I|<=r. Several such cuts are
# compatible if |B_i & B_j|<=s_i+s_j-r. On proper-flat chains the
# one-block corrections then add: a chain can encounter at most one cut.
import math, random, time
from functools import lru_cache as memo
import numpy as np
import sympy as sp

def C(n,k):
    return math.comb(n,k) if 0<=k<=n else 0
@memo(None)
def euler(n):
    if n<2:return (1,)
    prev=euler(n-1)
    return tuple((i+1)*(prev[i] if i<len(prev) else 0)+(n-i)*(prev[i-1] if i else 0)
                 for i in range(n))

# Append to h the penultimate-flat contribution
# m*H_F(x)*(x+...+x^(d-1)), using differences of coefficients.
def add(diff,f,m,d):
    if d<2 or not m:return
    for i,c in enumerate(f):
        diff[i+1]+=m*c;diff[i+d]-=m*c
def finish(diff,c):
    out=[];v=0
    for t in diff[:-1]:
        v+=t;out.append(v)
    out[0]+=c
    assert out==out[::-1]
    return tuple(out)
@memo(None)
def unif(r,n):
    if not r:return (1,)
    diff=[0]*(r+1)
    for i in range(r-1):
        add(diff,euler(i),C(n,i)*C(n-i-1,r-i-1),r-i)
    return finish(diff,C(n-1,r-1))

@memo(None)
def block(r,n,s,b):
    # Truncate U_{s,b} direct-sum Boolean_{n-b} to rank r.
    if r<=s or b==s:return unif(r,n)
    out=n-b
    if not out:return unif(s,b)
    diff=[0]*(r+1);c=0
    for i in range(s):
        for j in range(min(out,r-i-1)+1):
            d=r-i-j
            w=sum(C(b-i-1,t)*C(out-j,d-1-t) for t in range(s-i))
            if not(i+j):c=w
            add(diff,euler(i+j),C(b,i)*C(out,j)*w,d)
    for j in range(r-s-1):
        add(diff,block(s+j,b+j,s,b) if j else unif(s,b),
            C(out,j)*C(out-j-1,r-s-j-1),r-s-j)
    return finish(diff,c)
def gamma(h):
    g=[];d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(c*C(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def gap(g):
    d=len(g)-1;a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    roots=np.roots([math.exp(y-max(u)) for y in u[::-1]])
    if any(v.imag for v in roots):return -1
    z=sorted(math.log(abs(v)) for v in roots)
    return min(y-x for x,y in zip(z,z[1:]))
def test(r,n,blocks,tag):
    h=list(unif(r,n))
    for (s,b),cnt in blocks.items():
        one=block(r,n,s,b)
        assert len(one)==r
        for i,c in enumerate(one):h[i]+=cnt*(c-unif(r,n)[i])
    g=gamma(h);v=gap(g)
    if v<0:
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        cert=[(f.degree(),f.count_roots(-sp.oo,0),e) for f,e in p.sqf_list()[1]]
        if any(de!=nr for de,nr,e in cert):
            print("EXACT HIT",tag,r,n,blocks,h,g,cert,flush=True);raise SystemExit
    return v
rng=random.Random(875);start=time.monotonic();best={};checked=0
for it in range(6000):
    # Use a greedy actual block packing, with possibly several ranks.
    n=rng.randrange(9,43);r=rng.randint(3,min(23,n-3))
    blocks=[];types={}
    scales=[(s:=rng.randint((r+1)//2,r-1),rng.randint(s+1,min(n-r+s-1,2*s+5)))
            for j in range(rng.randrange(1,5))]
    for j in range(rng.randrange(30,350)):
        s,b=rng.choice(scales); mask=sum(1<<i for i in rng.sample(range(n),b))
        if all((t&mask).bit_count()<=s+u-r for u,t in blocks):
            blocks.append((s,mask));types[s,b]=types.get((s,b),0)+1
    for dual in (False,True):
        k=n-r if dual else r
        if k<5 or k>29:continue
        dic={(n-r-b+s,n-b):m for (s,b),m in types.items()} if dual else types
        v=test(k,n,dic,(it,dual,blocks));checked+=1
        if k not in best or v<best[k][0]:best[k]=(v,(k,n,dic))
    if time.monotonic()-start>100:break
print("exact-coefficient split matroids screened, including duals:",checked)
for k in sorted(best)[::3]:print(k,best[k])
```
