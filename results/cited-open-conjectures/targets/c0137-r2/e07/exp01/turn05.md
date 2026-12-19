```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd, isqrt, log, prod
from time import monotonic
import numpy as np
import sympy as s
from sympy.polys.specialpolys import dup_zz_cyclotomic_poly

# A monic sextic divisor need not have constant 1: it can have constant 2.
# Test this remaining case of the same nonreciprocal-sextic hypothesis.
# A hit only counts if the quotient after removing C and f has positive degree.
x = s.Symbol("x")
start = monotonic()
r = F(3,5)
D0 = 1 << 30
z0 = isqrt(2*D0**2)
Rlo, Rhi = F(z0,D0)/r**2, F(z0+1,D0)/r**2
# The three radii have product sqrt(2). Bound the simplex vertex outward.
forward = (Rhi,)*2 + (r,)*4
inverse2 = (2/Rlo,)*2 + (2/r,)*4
V = [int(sum(prod(q) for q in combinations(forward,k))) for k in range(1,6)]
P = [0]+[int(sum(z**k for z in forward)) for k in range(1,5)]
I = [0]+[int(sum(z**k for z in inverse2)) for k in range(1,5)]
print("constant-2 Vieta, forward Newton, scaled inverse Newton bounds:",
      V,P[1:],I[1:],flush=True)

def outside(co):
    w = [z*3**(6-i)*5**i for i,z in enumerate(co)][::-1]
    while len(w)>1:
        u,v = w[0],w[-1]
        if abs(u)<=abs(v):
            return False
        w = [u*h-v*j for h,j in zip(w[:-1],w[:0:-1])]
        g = reduce(gcd,w)
        w = [h//g for h in w]
    return True

def windows(co):
    D = 1<<42
    M,E = F(1),F(1)
    disks = []
    for z in np.roots(co):
        u,v = round(z.real*D),round(z.imag*D)
        a = [(1,0)]
        for i,k in enumerate(co[1:],1):
            b = [(h*u-j*v,h*v+j*u) for h,j in a]+[(0,0)]
            b[0] = b[0][0]+k*D**i,b[0][1]
            for l,(h,j) in enumerate(a,1):
                b[l] = b[l][0]+h,b[l][1]+j
            a = b
        H = 4
        while H*max(map(abs,a[1])) <= sum((abs(h)+abs(j))*H**i
                                          for i,(h,j) in enumerate(a) if i!=1):
            H *= 2
            assert H<=1<<22, ("disk",co)
        assert all((u-w)**2+(v-y)**2>(H+J)**2 for w,y,J in disks)
        disks.append((u,v,H))
        L = isqrt(u*u+v*v)
        lo,hi = F(L-H,D),F(L+1+H,D)
        assert hi<1 or lo>1, ("unit circle",co,lo,hi)
        M *= max(1,lo)
        E /= 1-(hi if hi<1 else 1/lo)
    # floor(8 log E / log M); its integer quotient by 4 is the short cutoff.
    target = E**8
    q = int(8*log(float(E))/log(float(M)))
    while M**(q+1)<=target:
        q+=1
    while M**q>target:
        q-=1
    return q

surv = []
st = Counter()
for a in range(V[0]+1):
    for e in range(-V[4],V[4]+1):
        for b in range(-V[1],V[1]+1):
            if abs(a*a-2*b)>P[2]:
                continue
            for d in range(-V[3],V[3]+1):
                if abs(e*e-4*d)>I[2]:
                    continue
                q,t = 3*a*b-a**3,6*e*d-e**3
                low = max(-V[2],-((P[3]-q)//3),-((I[3]-t)//12))
                high = min(V[2],(P[3]+q)//3,(I[3]+t)//12)
                for c in range(low,high+1):
                    if (a,c,e)<(0,0,0):
                        continue
                    u,v = 3+b+d+a+c+e,3+b+d-a-c-e
                    if min(u,v)<=0:
                        continue
                    if abs(a**4-4*a*a*b+2*b*b+4*a*c-4*d)>P[4]:
                        continue
                    if abs(e**4-8*e*e*d+8*d*d+16*e*c-32*b)>I[4]:
                        continue
                    co = (1,a,b,c,d,e,2)
                    neg = (1,-a,b,-c,d,-e,2)
                    copies = 1+(co!=neg)
                    st["Newton and endpoints"]+=copies
                    if not outside(co):
                        continue
                    st["Schur"]+=copies
                    f = s.Poly.from_list(co,x,domain=s.ZZ)
                    if f.intervals():
                        continue
                    st["no real root"]+=copies
                    if not f.is_irreducible:
                        continue
                    L = windows(co)
                    surv.append((co,u,v,L))
                    if co!=neg:
                        surv.append((neg,v,u,L))
    print("through |a| =",a,"survivors",len(surv),"seconds",
          round(monotonic()-start,1),flush=True)

K = max(L for _,_,_,L in surv)
mirror = {(n,2*n) for d in range(1,7) for n in map(int,s.divisors(2**d-1)) if n>1}
@lru_cache(None)
def meta(j):
    fs = s.factorint(j)
    ps = tuple(sorted(fs))
    phi = prod((p-1)*p**(v-1) for p,v in fs.items())
    h,rr = divmod(2*phi,1<<len(ps))
    assert not rr
    jp = ps[0] if len(ps)==1 else 1
    jm = 0 if j==2 else 1 if j%2 else jp if j%4==0 else ps[1] if len(ps)==2 else 1
    return h,phi,jp,jm,ps

pr = list(s.primerange(2,50))
k = 0
while 2*prod(F(p-1,2) for p in pr[:k+1])<=K:
    k+=1
J = int(F(K,2)*prod(F(2*p,p-1) for p in pr[:k]))
indices = [j for j in range(2,J+1) if meta(j)[0]<=K]
short = [j for j in indices if 4*meta(j)[0]<=K]
ratio = set()
for j in indices:
    for p in meta(j)[4]:
        m = j
        while m%p==0:
            m//=p
            if m>1 and meta(j)[1]!=meta(m)[1]:
                assert meta(m)[0]<=meta(j)[0] and meta(j)[1]>=2*meta(m)[1]
                ratio.add((m,j))
pairs = set(combinations(short,2)) | ratio | mirror
wanted = {(u,v) for _,u,v,_ in surv}
buckets = defaultdict(list)
@lru_cache(None)
def divs(n):
    return s.divisors(n)
for n,m in pairs:
    h,p,u,v,_ = meta(n)
    H,q,U,VV,_ = meta(m)
    if max(p,q)<6 or (p==q and p<12):
        continue
    w = 0 if (n,m) in mirror else max(h,H)*(1 if (n,m) in ratio else 4)
    if w>K:
        continue
    for i in divs(u+U):
        for j in divs(v+VV):
            if (i,j) in wanted:
                buckets[i,j].append((w,n,m))
for bucket in buckets.values():
    bucket.sort()
print("box",dict(st),"irreducibles",len(surv),"cutoffs",K//4,K,
      "largest index",max(indices),"indices",len(indices),
      "worst polynomial",max(surv,key=lambda row:row[-1]),flush=True)

@lru_cache(None)
def cyclovalue(j,t):
    pos,neg = [j],[]
    for p in meta(j)[4]:
        pos,neg = pos+[d//p for d in neg],neg+[d//p for d in pos]
    a,b = divmod(prod(t**d-1 for d in pos),prod(t**d-1 for d in neg))
    assert b==0
    return a

@lru_cache(None)
def cyclo(j):
    return s.Poly.from_list(dup_zz_cyclotomic_poly(j,s.ZZ),x,domain=s.ZZ)

def evaluate(co,t):
    z=0
    for a in co:
        z=z*t+a
    return z

stats = Counter()
ordinary_hits = []
for co,u,v,L in surv:
    bucket = buckets.get((u,v),())
    end = bisect_right(bucket,(L+1,))-0
    if not end:
        continue
    t = evaluate(co,11)
    assert t>1
    residues = {}
    stats["endpoint and window compatible comparisons"]+=end
    for _,n,m in bucket[:end]:
        if n not in residues:
            residues[n]=cyclovalue(n,11)%t
        if m not in residues:
            residues[m]=cyclovalue(m,11)%t
        if (residues[n]+residues[m])%t:
            continue
        stats["pass at 11"]+=1
        if (cyclovalue(n,13)+cyclovalue(m,13))%evaluate(co,13):
            continue
        stats["pass at 13"]+=1
        f = s.Poly.from_list(co,x,domain=s.ZZ)
        S = cyclo(n)+cyclo(m)
        if not S.rem(f).is_zero:
            continue
        gap = abs(meta(n)[1]-meta(m)[1])
        if gap:
            C = S.gcd(s.Poly(x**gap-1,x,domain=s.ZZ))
        else:
            C = s.Poly(1,x,domain=s.ZZ)
            for g,k in S.factor_list()[1]:
                if g.is_cyclotomic:
                    C *= g**k
        Q = S.exquo(C*f)
        assert C*f*Q==S
        stats["exact sextic divisibilities"]+=1
        if Q.degree()>0:
            stats["counterexamples"]+=1
            print("COUNTEREXAMPLE:",n,m,"f",f.as_expr(),
                  "C",C.as_expr(),"Q",Q.as_expr(),flush=True)
        else:
            assert Q.as_expr()==1
            ordinary_hits.append((n,m,C.degree()))
print("constant-2 sextic search:",dict(stats),"counterexamples",stats["counterexamples"])
print("all hits with Q=1, as (n,m,deg C):",sorted(ordinary_hits))
print("elapsed",round(monotonic()-start,1))
```
