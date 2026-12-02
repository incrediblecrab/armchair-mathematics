```python
from pathlib import Path
import tempfile, sys, json, time, importlib.util
from ctypes.util import find_library

work = Path(tempfile.mkdtemp(prefix="chow_freeprod_", dir=".")).resolve()
print("WORK", work.name, flush=True)
print("arithmetic", {m: importlib.util.find_spec(m) is not None for m in ("flint","gmpy2")}, "libflint", find_library("flint"), flush=True)
print("prior indexes", sorted({p.name for pat in ("*uncovered*","*allq*","*all_q*","*freeprod*") for p in Path(".").glob(pat) if p.is_file()}), flush=True)

src = r'''
from functools import cache
from math import comb

@cache
def G(q,i,j):
    if j<0 or j>i: return 0
    if j==0 or j==i: return 1
    return G(q,i-1,j-1)+q**j*G(q,i-1,j)

def add(A,B,c):
    for i,b in enumerate(B):
        A[i]+=c*b

@cache
def gap(P,e,top):
    # Gamma basis of (-1)^(e+1) [e+1], or [e] for the last step.
    assert e>0
    b=e-int(top)
    V=[0]*(len(P)+b//2)
    for k in range(b//2+1):
        m=(-1 if (e+1+k)%2 else 1)*comb(b-k,k)
        for j,c in enumerate(P):
            V[k+j]+=m*c
    return tuple(V)

@cache
def product(q,i,k):
    # F* for PG(i-1,q) times a Boolean lattice of rank k.
    if not i+k: return (1,)
    A=[0]*(1+(i+k)//2)
    for j in range(i+1):
        for z in range(k+1):
            e=i+k-j-z
            if e: add(A,gap(product(q,j,z),e,False),G(q,i,j)*comb(k,z))
    return tuple(A)

@cache
def lower(q,a,k,b,cap,top):
    # Lower flats with specified ordinary right subsets of total size k.
    A=[0]*(1+(b-int(top))//2)
    for j in range(cap+1):
        add(A,gap(product(q,j,k),b-j-k,top),G(q,a,j))
    return tuple(A)

@cache
def single(q,a,s,l,p):
    # [C(n,p)] F* for a left-full flat containing the whole n-block
    # and l specified elements of the other, still proper, block.
    b=a+s+l
    A=[0]*(1+b//2)
    cap=a if p<s else a-1-(p-s)
    for z in range(l+1):
        add(A,lower(q,a,p+z,b,cap,False),comb(l,z))
        if z<l:
            add(A,gap(single(q,a,s,z,p),l-z,False),comb(l,z))
    return tuple(A)

def table(q,a,s,h):
    # Gamma = sum C(n,p) C(m,z) T[p,z](t).
    r=a+s+h
    T={}
    for p in range(a+s):
        for z in range(min(a+h,r-p)):
            cap=a if p<s and z<h else a-1-max(0,p-s)-max(0,z-h)
            A=list(lower(q,a,p+z,r,cap,True))
            if z<h: add(A,gap(single(q,a,s,z,p),h-z,True),1)
            if p<s: add(A,gap(single(q,a,h,p,z),s-p,True),1)
            if any(A): T[p,z]=tuple(A)
    return T

def at(T,n,m):
    A=[0]*len(next(iter(T.values())))
    for (p,z),v in T.items():
        add(A,v,comb(n,p)*comb(m,z))
    return tuple(A)

def whole(g,D):
    A=[0]*(D+1)
    for j,c in enumerate(g):
        for k in range(D-2*j+1): A[j+k]+=c*comb(D-2*j,k)
    return tuple(A)

def direct(q,a,s,h,n,m):
    # Independent numeric flat enumeration using the rank-increase test;
    # all coefficients here are in x, not the gamma basis.
    def rk(i,k,l):
        return min(i+k+l,a+min(k,s)+min(l,h))
    flats=[]
    for i in range(a+1):
        for k in range(n+1):
            for l in range(m+1):
                b=rk(i,k,l)
                if i<a and rk(i+1,k,l)==b: continue
                if k<n and rk(i,k+1,l)==b: continue
                if l<m and rk(i,k,l+1)==b: continue
                flats.append((b,i,k,l))
    done=[]
    for b,i,k,l in sorted(flats):
        top=(i,k,l)==(a,n,m)
        A=[0]*(b+1-int(top))
        if b==0: A[0]=1
        for c,j,p,z,F in done:
            if j>i or p>k or z>l: continue
            e=b-c
            assert e>0
            mult=(-1 if e%2==0 else 1)*G(q,i,j)*comb(k,p)*comb(l,z)
            for d,f in enumerate(F):
                for v in range(e+1-int(top)): A[d+v]+=mult*f
        if top: return tuple(A)
        done.append((b,i,k,l,A))
    raise AssertionError("no maximum")
'''
(work/"fp.py").write_text(src)
sys.path.insert(0,str(work))
from fp import *

for q,a,s,h,u,v in [(3,2,2,1,3,5),(5,3,1,2,5,3),(7,4,3,2,3,6),(9,6,2,1,7,5)]:
    T=table(q,a,s,h)
    g=at(T,s+u,h+v)
    H=direct(q,a,s,h,s+u,h+v)
    assert whole(g,a+s+h-1)==H
    print("inversion check", (q,a,s,h,u,v), g, flush=True)

start=time.monotonic()
for q in (3,5,7,9):
    data={}
    for r in range(9,18):
        for a in range(1,r-1):
            for s in range(1,(r-a)//2+1):
                h=r-a-s
                T=table(q,a,s,h)
                data[f"{a},{s},{h}"]=[[p,z,*v] for (p,z),v in T.items()]
    assert len(data)==338
    (work/f"tables{q}.json").write_text(json.dumps(data,separators=(",",":")))
    print("field",q,"triples",len(data),"nonzero binomial rows",sum(map(len,data.values())),"seconds",round(time.monotonic()-start,1),flush=True)
    for f in (gap,lower,single,product): f.cache_clear()
```
