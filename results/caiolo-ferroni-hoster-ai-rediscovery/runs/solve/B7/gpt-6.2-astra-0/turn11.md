```python
# Duals of simple rank-three matroids. A long line in the original gives a
# non-Boolean lower interval in the dual, even when the dual rank is large.
from functools import lru_cache
from collections import Counter
from math import comb, log, exp
import random, time
import numpy as np
import sympy as sp

C = lru_cache(None)
def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def eval_FH(r,rows):
    dif=[0]*(r+2); h=[0]*(r+1)
    for m,n,f in rows:
        d=r-m
        u=n*(-1)**d
        for j,b in enumerate(f):
            v=u*b
            dif[j]-=v; dif[j+d+1]+=v; h[j+d]+=v
    for j in range(1,r+1): dif[j]+=dif[j-1]
    h=[a+b for a,b in zip(h,dif)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(dif[:-1]),tuple(h[:-1])

@C
def boolean(r):
    if not r:return (1,)
    return eval_FH(r,[(j,comb(r,j),boolean(j)) for j in range(r)])[0]

@C
def circuit_plus_free(c,b):
    # F* for U_{c-1,c} direct sum b coloops.
    r=c-1+b
    if c==1:return boolean(b)
    rows=[]
    for j in range(r):
        u=comb(b+c,j)-choose(b,j-c)-c*choose(b,j-c+1)
        if u:rows.append((j,u,boolean(j)))
    for i in range(b):
        rows.append((i+c-1,comb(b,i),circuit_plus_free(c,i)))
    return eval_FH(r,rows)[0]

@C
def base(n):
    r=n-3
    return eval_FH(r,[(m,comb(n,m),boolean(m)) for m in range(r)])[1]

@C
def change(n,h):
    r=n-3;rows=[]
    # Complements of size z>=4 that cease to be cyclic spanning sets.
    for z in range(4,min(n,h+1)+1):
        m=n-z;u=choose(h,z)+(n-h)*choose(h,z-1)
        if u:rows.append((m,-u,boolean(m)))
    # Complements of cyclic rank-two sets Z on this line. Their dual
    # lower intervals are U_{n-h-1,n-h} times a Boolean of rank h-|Z|.
    for z in range(3,h+1):
        m=n-z-1
        rows.append((m,comb(h,z),circuit_plus_free(n-h,h-z)))
    return eval_FH(r,rows)[1]

def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g

def test(n,lines):
    h=list(base(n))
    for k,v in lines.items():
        h=[a+v*b for a,b in zip(h,change(n,k))]
    g=gamma(h);m=len(g)-1
    assert min(g)>0
    logs=[log(v) for v in g];s=(logs[0]-logs[-1])/m
    logs=[v+i*s for i,v in enumerate(logs)]
    roots=sorted(abs(i) for i in np.roots([exp(v-max(logs)) for v in reversed(logs)]))
    def sign(t):
        a,b=float(t).as_integer_ratio();v=g[-1];w=b
        for c in g[-2::-1]:v=v*a+c*w;w*=b
        return (v>0)-(v<0)
    if all(sign(-exp(s)*(a*b)**.5)==(-1)**i for i,(a,b) in enumerate(zip(roots,roots[1:]),1)):
        return True
    # Fall back to exact signs on a geometric grid before invoking Sturm.
    old=1;num=0
    for e in range(-2*n,2*n):
        for j in range(16,32):
            z=sign(-2.**e*j/16)
            if z and z!=old:old=z;num+=1
        if num==m:return True
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    if all(f.count_roots(-sp.oo,0)==f.degree() for f,k in p.sqf_list()[1]):return True
    print("CANDIDATE n, line histogram, H, gamma:",n,lines,h,g,flush=True)
    return False

# Each listed line is a block of a linear hypergraph. Complete the incidence
# structure with 2-point lines on all uncovered pairs; this defines a matroid.
rng=random.Random(8781);seen=set();start=time.monotonic()
for trial in range(2500):
    n=rng.choice([9,12,16,20,25,30,36,45,54,64,78])
    t=rng.randrange(4);blocks=[]
    if t<2:
        # Parallel classes of disjoint large lines, or a pencil of lines.
        a=t
        while a+3-t<=n:
            k=rng.randint(3,min(n-a+t,n-2))
            blocks.append(set(range(a,a+k-t))|({0} if t else set()))
            a+=k-t
            if rng.randrange(5)==0:break
    else:
        for i in range(80):
            lim=min(n-2,max(3,int(n**.5)*2)) if i else n-2
            k=rng.randint(3,lim)
            B=set(rng.sample(range(n),k))
            if all(len(B&A)<=1 for A in blocks):blocks.append(B)
    lengths=Counter(map(len,blocks));key=n,tuple(sorted(lengths.items()))
    if key in seen:continue
    seen.add(key)
    if not test(n,lengths):
        print("explicit lines:",[sorted(B) for B in blocks]);break
    if time.monotonic()-start>160:break
print("distinct parameter sets tested:",len(seen),"seconds:",round(time.monotonic()-start,1))
```
