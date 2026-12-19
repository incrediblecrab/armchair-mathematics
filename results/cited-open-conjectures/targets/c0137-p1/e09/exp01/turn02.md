```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from functools import reduce
from ctypes.util import find_library
from shutil import which
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import json
import sympy as sp

start = monotonic()
print("Additional exact arithmetic backends:",
      {k:find_library(k) for k in ("ntl","gmp","gmpxx","giac","singular","symmetrica")},
      {k:which(k) for k in ("Singular","gap","M2","kash","g++")}, flush=True)

# n/phi(n) <= (2*3*5*7)/(1*2*4*6) when n has <=4 distinct
# prime divisors. Five would already give phi(n) >= 1*2*4*6*10.
B = 341
N = (B*35)//8
phi = list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for i in range(p,N+1,p):
            phi[i] -= phi[i]//p
groups = defaultdict(list)
for n in range(2,N+1):
    if phi[n]<=B:
        groups[phi[n]].append(n)
x = sp.Symbol("x")
P = {n:tuple(map(int,reversed(sp.cyclotomic_poly(n,x,polys=True).all_coeffs())))
     for n in range(1,N+1) if phi[n]<=B}
def ev(c,t):
    v=0
    for a in reversed(c):
        v=v*t+a
    return v
V={n:ev(c,257) for n,c in P.items()}
orders=sorted(P,key=lambda n:(len(P[n]),n))
sparse={n:[(i,v) for i,v in enumerate(c[:-1]) if v] for n,c in P.items()}

def trydiv(s,n):
    k=len(P[n])-1
    w=s[:]
    q=[0]*(len(w)-k)
    for i in range(len(q)-1,-1,-1):
        a=q[i]=w[k+i]
        if a:
            for j,b in sparse[n]:
                w[i+j]-=a*b
    return None if any(w[:k]) else q

# y=x+1/x; C_j(y)=x^j+x^-j, with coefficients in ascending order.
C=[[2],[0,1]]
for j in range(2,172):
    c=[0]+C[-1]
    for i,b in enumerate(C[-2]):
        c[i]-=b
    C.append(c)
def trace(s):
    k=len(s)//2
    assert len(s)==2*k+1 and s==s[::-1]
    t=[s[k]]+[0]*k
    for j in range(1,k+1):
        a=s[k+j]
        if a:
            for i,b in enumerate(C[j]):
                t[i]+=a*b
    return t

def lift(t):
    from math import comb
    k=len(t)-1
    s=[0]*(2*k+1)
    for j,a in enumerate(t):
        if a:
            for i in range(j+1):
                s[k+j-2*i]+=a*comb(j,i)
    return s

def lift_check(t):
    k=len(t)-1
    if k%2:
        return "odd half-degree"
    for v in (ev(t,2),ev(t,-2)):
        if v<0 or v!=isqrt(v)**2:
            return "endpoint nonsquare"
    # A reciprocal-pair split of the primitive lift would have
    # t(2*cos(theta))=|G(exp(i*theta))|^2 >= 0 everywhere.
    for q in (1,2,4,8,16,32):
        for p in range(-2*q+1,2*q,1 if q==1 else 2):
            v,h=t[-1],1
            for b in reversed(t[:-1]):
                h*=q
                v=v*p+b*h
            if v<0:
                return "negative trace"
    return "undecided"

records=[]
stats=Counter()
proofs=Counter()
unique=set()
for d,ns in sorted(groups.items()):
    for n,m in combinations(ns,2):
        s=[a+b for a,b in zip(P[n],P[m])]
        original=s[:]
        u=V[n]+V[m]
        content=reduce(gcd,s)
        assert content in (1,2)
        s=[a//content for a in s]
        u//=content
        cyc=[]
        for h in orders:
            if len(P[h])>len(s):
                break
            if u%V[h]:
                continue
            e=0
            while len(s)>=len(P[h]) and u%V[h]==0:
                z=trydiv(s,h)
                if z is None:
                    break
                e+=1
                s=z
                u//=V[h]
            if e:
                cyc.append((h,e))
        assert u==ev(s,257)
        # Reconstruct the factorization coefficient-by-coefficient.
        w=[a*content for a in s]
        for h,e in cyc:
            for _ in range(e):
                z=[0]*(len(w)+len(P[h])-1)
                for i,b in enumerate(P[h]):
                    if b:
                        for j,a in enumerate(w):
                            z[i+j]+=b*a
                w=z
        assert w==original
        t=trace(s)
        assert lift(t)==s
        reason=lift_check(t) if len(t)>1 else "scalar"
        proofs[reason]+=1
        stats["pairs"]+=1
        stats["cyclotomic factors stripped"]+=bool(cyc)
        stats["repeated cyclotomic"]+=any(e>1 for _,e in cyc)
        if len(t)==1:
            assert s==[1] and content==2
        else:
            unique.add(min(tuple(t),tuple((-1)**((len(t)-1-i)%2)*a for i,a in enumerate(t))))
        records.append([d,n,m,content,cyc,t,reason])

out=Path(mkdtemp(prefix="nicol-quartics-",dir=".")).resolve()/"traces.json"
out.write_text(json.dumps(records,separators=(",",":")))
print("Exact stripping:",dict(stats),"primitive lift checks:",dict(proofs),
      "distinct nonconstant traces up to reflection:",len(unique),
      "checkpoint:",str(out),"seconds:",round(monotonic()-start,2),flush=True)
print("First undecided lifts:",
      [(d,n,m,len(t)-1) for d,n,m,c,h,t,r in records if r=="undecided"][:30],flush=True)

small=Counter()
for t in sorted(unique,key=lambda a:(len(a),a)):
    if len(t)>26:
        break
    g=sp.Poly.from_list(list(reversed(t)),x,domain=sp.ZZ)
    c,fac=g.factor_list()
    small["irreducible" if sum(int(e) for f,e in fac)==1 else "split"]+=1
    if sum(int(e) for f,e in fac)>1:
        print("TRACE SPLIT:",t,c,[(tuple(map(int,f.all_coeffs())),e) for f,e in fac],flush=True)
print("Exact trace factorizations, degree <=25, up to reflection:",dict(small),flush=True)
```
