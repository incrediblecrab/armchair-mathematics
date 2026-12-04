```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint

# Isolate historical four-cut uncertainty on the reciprocal targets.
# A positive-rank four-index curve cannot give a finite-slope four-cut.
sym=[0,0,0,2,2,6,2,10,8,22,10,56,0,52,10,132,162,358,32,686,648,1282,10,1356,2080,4422,162,11410,8704,25536,8192,49496,10912,262,10248,72450,8226,230882,133634,721200,524288,377644,139296,270772,163970,155648,2621440,2571662,8388640,16916028,10616970,1050630,35651624,43715024,133120,142611096,176718338]
other=[(0,5,8,9),(0,7,15,16),(0,9,24,25),(0,11,35,36),(0,13,48,49),(0,16,21,25),(0,24,45,49),(0,27,32,35),(0,33,40,49)]
old6=[(0,6,11,32,37,43),(0,18,26,29,37,55),(0,3,26,27,50,53)]
targets=[(0,16,17,18,25,50),(0,18,25,26,27,50)]
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v
def mask(s): return sum(1<<x for x in s)
def rev(s): return tuple(s[-1]-x for x in reversed(s))
def place(s):
    for g in range(1,56//s[-1]+1):
        for a in range(57-g*s[-1]): yield tuple(a+g*i for i in s)
def norm(s):
    g=gcd(*(i-s[0] for i in s)); return tuple((i-s[0])//g for i in s)
def square(n): return n>=0 and isqrt(n)**2==n
tab=[0]*57**3
for b in other+[(0,i,k-i,k) for k,m in enumerate(sym) for i in bits(m)]:
    for s in place(b):
        for j in range(4):
            x,y,z=s[:j]+s[j+1:]
            for p,q,r in ((x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)):
                tab[(p*57+q)*57+r]|=1<<s[j]
def complete(s):
    m=mask(s); rem=((1<<57)-1)^m
    for x,y,z in combinations(s,3): rem&=~tab[(x*57+y)*57+z]
    def visit(cur,chosen,pairs,free,need):
        if need==1:
            for x in bits(free): yield cur|(1<<x)
            return
        while free.bit_count()>=need:
            v=free&-free; free-=v; x=v.bit_length()-1; ban=0
            for addr in pairs: ban|=tab[addr+x]
            avail=free&~ban
            if avail.bit_count()>=need-1:
                yield from visit(cur|v,chosen+(x,),pairs+tuple((y*57+x)*57 for y in chosen),avail,need-1)
    yield from visit(m,s,tuple((x*57+y)*57 for x,y in combinations(s,2)),rem,7)
surv={m:2*k+d for k,t in enumerate(targets) for d,b in enumerate((t,rev(t))) for v in place(b) for m in complete(v)}
assert len(surv)==84
for bad in other:
    s=rev(bad)
    for v in place(s):
        t=v[0]-((v[-1]-v[0])//s[-1] if s==(0,3,8,35) else 0)
        c=next(x-t for x in v if x!=t)
        m0=mask(v); forbidden=mask(x for x in range(57) if not square(c*(x-t)))
        surv={m:k for m,k in surv.items() if not (m&m0==m0 and m&forbidden)}
for b in old6:
    for v in place(b):
        w=mask(v); surv={m:k for m,k in surv.items() if m&w!=w}
assert len(surv)==60

def add(P,Q,R):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    m=(sum((x-r)*(x-s) for r,s in combinations(R,2))/(2*y) if x==w else (v-y)/(w-x))
    xx=m*m+sum(R)-x-w
    return xx,m*(x-xx)-y
@lru_cache(None)
def trivial_point_order(s):
    _,i,j,k=s; R=(-j*k,-i*k,-i*j); P=F(0),F(i*j*k)
    V=P
    for n in range(2,9):
        V=add(V,P,R)
        if V is None: return n
    return 0  # full rational 2-torsion: Mazur excludes any larger point order

uses=defaultdict(set)
for m in surv:
    for w in combinations(bits(m),4):
        b=norm(w); uses[min(b,rev(b))].add(m)
pending=[b for b in sorted(uses) if trivial_point_order(b)]
print("Four-subshapes modulo reflection:",len(uses),"with torsion at infinity:",len(pending),
      "orders:",sorted(Counter(trivial_point_order(b) for b in pending).items()),flush=True)
assert all(i+j==k for _,i,j,k in pending)

def witness(i,j,umax,vmax):
    # For symmetric shapes the translated roots are 0,-i^2,-j^2.
    # This curve already has order four; Mazur bounds torsion exponent by 8.
    R=(0,-i*i,-j*j)
    ds=[1]
    for p in factorint(i*j): ds += [int(p)*d for d in ds]
    U=[(u,u*u) for u in range(1,umax+1)]
    for v in range(1,vmax+1):
        vv=v*v; iv=i*i*vv; jv=j*j*vv
        for ad in ds:
            for d in (ad,-ad):
                for u,uu in U:
                    a=d*uu
                    if a==i*j*vv or a==-i*j*vv or gcd(u,v)!=1: continue
                    n=d*(a+iv)*(a+jv)
                    if n<=0 or not square(n): continue
                    P=F(a,vv),F(u*isqrt(n),v**3)
                    assert P[1]**2==P[0]*(P[0]+i*i)*(P[0]+j*j)
                    V=P
                    for _ in range(3): V=add(V,V,R)
                    if V is not None: return P
proved={}; todo=pending
for U,V in ((70,6),(500,25),(2200,60)):
    remain=[]
    for b in todo:
        P=witness(b[1],b[2],U,V)
        if P is None: remain.append(b)
        else: proved[b]=P
    todo=remain
    print("search (u,v) bounds",U,V,"certified positive rank",len(proved),"remaining",len(todo),flush=True)
    if not todo: break
blocked=set().union(*(uses[b] for b in todo))
print("Unresolved four-shapes and multiplicities:",[(b,len(uses[b])) for b in todo])
print("Of 60, sets with EVERY four-subcurve certified positive rank:",len(set(surv)-blocked),
      "by oriented target:",sorted(Counter(surv[m] for m in set(surv)-blocked).items()))
for s in targets:
    sub=[min(norm(w),rev(norm(w))) for w in combinations(s,4)]
    print("Seed",s,"four-subcurves certified positive rank:",
          sum(trivial_point_order(b)==0 or b in proved for b in sub),"of 15")
print("Symmetric positive-rank certificates (i,j,x,y):")
for (_,i,j,k),P in sorted(proved.items()): print(i,j,str(P[0]),str(P[1]))
```
