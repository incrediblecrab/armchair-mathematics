```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt, prod
from sympy import factorint

# Audit the remaining overlap with *all* rank-zero symmetric-six cuts,
# including any not recognized by the earlier 2-Selmer upper bounds.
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
def sq(n): return n>=0 and isqrt(n)**2==n
tab=[0]*57**3
for b in other+[(0,23,24,47)]+[(0,i,k-i,k) for k,m in enumerate(sym) for i in bits(m)]:
    for s in place(b):
        for j in range(4):
            for x,y,z in permutations(s[:j]+s[j+1:]):
                tab[(x*57+y)*57+z]|=1<<s[j]
def complete(s):
    if any(tab[(x*57+y)*57+z]&(1<<w) for x,y,z,w in combinations(s,4)):
        return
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
for bad in other:
    s=rev(bad)
    for v in place(s):
        t=v[0]-((v[-1]-v[0])//s[-1] if s==(0,3,8,35) else 0)
        c=next(x-t for x in v if x!=t)
        m0=mask(v); forbidden=mask(x for x in range(57) if not sq(c*(x-t)))
        surv={m:k for m,k in surv.items() if not (m&m0==m0 and m&forbidden)}
for b in old6:
    for v in place(b):
        w=mask(v); surv={m:k for m,k in surv.items() if m&w!=w}
assert len(surv)==56

uses=defaultdict(set)
for m in surv:
    pairs=defaultdict(list)
    for x,y in combinations(bits(m),2): pairs[x+y].append((x,y))
    for ps in pairs.values():
        for triple in combinations(ps,3):
            s=norm(tuple(sorted(v for p in triple for v in p)))
            uses[s].add(m)

def models(s):
    w=[s[-1]-2*i for i in s[:3]]; g=gcd(*w)
    rr=tuple(sorted((x//g)**2 for x in w)); S=prod(rr)
    return rr,tuple(sorted(-S//r for r in rr))

def add(P,Q,R):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    a=(sum((x-r)*(x-s) for r,s in combinations(R,2))/(2*y) if x==w else (v-y)/(w-x))
    xx=a*a+sum(R)-x-w
    return xx,a*(x-xx)-y
def nontorsion(P,R):
    assert P[1]**2==prod(P[0]-r for r in R)
    Q=P
    for _ in range(3): Q=add(Q,Q,R)
    return add(Q,add(Q,Q,R),R) is not None  # Mazur: exponent divides 24

def chart_search(R,U,V):
    # x=r+d*(u/v)^2. In each chart only squarefree divisors of
    # (r-r1)(r-r2) can be d. Use local filters only to speed discovery.
    charts=[]
    for r in R:
        a,b=[r-j for j in R if j!=r]
        ds=[1]
        for p in factorint(abs(a*b)): ds += [int(p)*d for d in ds]
        charts.extend((d,r,a,b) for n in ds for d in (n,-n))
    for d,r,a,b in sorted(charts,key=lambda x:abs(x[0])):
        mods=[]
        for p in (7,11,13,17,19,23,29,31):
            qr={i*i%p for i in range(p)}
            good={u for u in range(p) if d*(d*u*u+a)*(d*u*u+b)%p in qr}
            if len(good)<p: mods.append((p,good,d%p in qr))
        for v in range(1,V+1):
            flags=bytearray(b'\1')*(U+1); flags[0]=0
            for p,good,inf in mods:
                if v%p==0:
                    if not inf: break
                else:
                    for j in set(range(p))-{u*v%p for u in good}:
                        flags[j::p]=bytes(len(flags[j::p]))
            else:
                vv=v*v
                for u,on in enumerate(flags):
                    if not on or gcd(u,v)!=1: continue
                    z=d*u*u
                    n=d*(z+a*vv)*(z+b*vv)
                    if n<=0 or not sq(n): continue
                    P=F(r)+F(z,vv),F(u*isqrt(n),v**3)
                    if nontorsion(P,R): return P
cert={}
curves={R for s in uses for R in models(s)}
for R in curves:
    for x in (0,):
        n=prod(x-r for r in R)
        if n>0 and sq(n):
            P=F(x),F(isqrt(n))
            if nontorsion(P,R): cert[R]=P
for U,V in ((50,3),(300,14),(1400,45)):
    for R in sorted(curves-cert.keys()):
        P=chart_search(R,U,V)
        if P: cert[R]=P
    print("Bounds",U,V,"certified positive rank:",len(cert),"of",len(curves),flush=True)
    if len(cert)==len(curves): break
unresolved=set()
for s,ms in sorted(uses.items()):
    print("Symmetric subshape",s,"multiplicity",len(ms),"quotient points",
          [tuple(map(str,cert[R])) if R in cert else None for R in models(s)])
    if any(R not in cert for R in models(s)): unresolved.update(ms)
verified=set(surv)-unresolved
print("Reciprocal exclusions surviving every rank-zero symmetric-six quotient cut:",
      len(verified),"of 56 certified here; by oriented target:",
      sorted(Counter(surv[m] for m in verified).items()))
print("This does not test the unnamed historical five-shape table.")
```
