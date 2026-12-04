```python
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, isqrt
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc

start=monotonic()
def shape(v):
    a=v[0]
    w=tuple(x-a for x in v)
    g=gcd(*w)
    w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in w[::-1]))
def places(w):
    for v in {w,tuple(w[-1]-i for i in w[::-1])}:
        for h in range(1,56//v[-1]+1):
            for j in range(57-h*v[-1]):
                yield tuple(j+h*i for i in v)
def sq(x): return x>=0 and isqrt(x)**2==x

# Positive witnesses for short submasks. Never infer impossibility from
# absence in this bounded catalogue. Search for masks robust to that omission.
windows={}
for q in range(1,1801):
    groups=defaultdict(list)
    for r in range(1,q+1):
        if gcd(r,q)==1: groups[r*r%q].append(r)
    for rs in groups.values():
        roots=sorted(r+k*q for k in range(8) for r in rs)
        j=0
        for i,r in enumerate(roots):
            j=max(i+1,j)
            while j<len(roots) and roots[j]**2-r*r<=56*q: j+=1
            if j-i<5: continue
            v=tuple((s*s-r*r)//q for s in roots[i:j])
            if v not in windows: windows[v]=(r*r,q)
witness={}
for v,(a,q) in windows.items():
    for k in (5,6):
        for t in combinations(v[1:],k-1):
            u=(0,)+t
            s=shape(u)
            if s not in witness: witness[s]=(a,q,u)
print("Actual short-pattern catalogue:",len(windows),"windows;",
      Counter(map(len,witness)),flush=True)

# Every permitted quartet has an explicit nontorsion point on its Jacobian.
# Positivity of rank is invariant under the affine shape equivalences.
def infinite(b,c,d,x,y,z):
    p=1009
    A=(b*c+b*d+c*d)%p; B=b*c*d*(b+c+d)%p
    inv=pow(z,-1,p)
    P=(x*inv**2%p,y*inv**3%p)
    def add(S,T):
        if S is None:return T
        if T is None:return S
        x,y=S; u,v=T
        if x==u and (y+v)%p==0:return None
        m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        z=(m*m-A-x-u)%p
        return z,(m*(x-z)-y)%p
    D=add(P,P); H=add(D,D)
    return add(D,H) is not None and add(H,H) is not None

positive={}
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        k=(0,b,c,d)
        if shape(k)!=k:continue
        if infinite(b,c,d,0,b*c*d,1):
            positive[k]=(0,b*c*d,1);continue
        for den in (1,2):
            r,s,t=(-c*d*den**2,-b*d*den**2,-b*c*den**2)
            for lo,hi in ((r+1,s),(t+1,5001)):
                for x in range(lo,hi):
                    n=(x-r)*(x-s)*(x-t)
                    if sq(n) and gcd(x,den)==1 and infinite(b,c,d,x,isqrt(n),den):
                        positive[k]=(x,isqrt(n),den);break
                if k in positive: break
            if k in positive: break

old=(0,1,2,4,7,20,29,30,33,41,42,51,56)
def missing(v,k,span):
    return [t for t in combinations(v,k) if (s:=shape(t))[-1]<=span and s not in witness]
print("Previous survivor, unwitnessed primitive short subsets:",
      [(k,len(missing(old,k,18))) for k in (5,6)],flush=True)

bad={(0,1,4,5,6,14),shape((0,6,13,15,16,18)),(0,1,12,22,51,53),
     (0,3,4,10,13),shape((0,1,3,8,46,51,53,54))}
for t in combinations(range(1,57),3):
    s=(0,)+t
    if shape(s)==s and s not in positive:bad.add(s)
base=CardEnc.equals(list(range(1,58)),bound=13,top_id=57)
sol=Solver(name="cadical195",bootstrap_with=base.clauses)
sol.add_clause([1])
def forbid(s):
    for v in places(s): sol.add_clause([-i-1 for i in v])
for s in sorted(bad):forbid(s)
# Stricter than necessary, safely used only to look for a survivor:
# no 12-hit length <=54 subwindow except one for which all extremal
# short submasks below have exhibited witnesses. Also retain known bounds.
bounds=[]
for h in range(1,12):
    for j in range(57):
        for n in range(6,min(54,(56-j)//h+1)+1):
            cap=sum(sq(1+24*i) for i in range(n))
            v=tuple(j+h*i for i in range(n))
            bounds.append((sum(1<<i for i in v),cap,v))
top=base.nv
def cut_bounds(v):
    global top
    m=sum(1<<i for i in v)
    violated=[(cap,inds) for mask,cap,inds in bounds if (mask&m).bit_count()>cap]
    for cap,inds in violated:
        enc=CardEnc.atmost([i+1 for i in inds],bound=cap,top_id=top)
        top=enc.nv;sol.append_formula(enc.clauses)
    return len(violated)

# Gradually harden only the auxiliary witness requirements. Print each
# success immediately, so that a hard later tier cannot conceal it.
seen=set(bad)
for l5,l6 in ((12,14),(18,18),(18,22),(20,26),(24,30),(28,36),(36,44),(56,56)):
    success=False
    for it in range(1000):
        if monotonic()-start>235:break
        sol.conf_budget(30000)
        ans=sol.solve_limited()
        if ans is not True:
            print("Auxiliary witness tier",l5,l6,"UNSAT" if ans is False else "budget limit",flush=True)
            break
        v=tuple(sorted(x-1 for x in sol.get_model() if 1<=x<=57))
        cuts=cut_bounds(v)
        ms=missing(v,5,l5)+missing(v,6,l6)
        for t in ms:
            s=shape(t)
            if s not in seen:
                forbid(s);seen.add(s)
        if cuts or ms:continue
        quads={shape(t) for t in combinations(v,4)}
        assert quads<=positive.keys()
        print("SURVIVOR",v,"all 715 quartet placements positive rank;",
              "all primitive-span <=",(l5,l6),"five/six subsets witnessed;",
              "placement counts",tuple(sum(shape(t)[-1]<=L for t in combinations(v,k))
                                      for k,L in ((5,l5),(6,l6))),"distinct quartet shapes",len(quads),
              "elapsed",round(monotonic()-start,1),flush=True)
        print("Witnessed masks within primitive span 18:",
              [(s,witness[s]) for s in sorted({shape(t) for k in (5,6) for t in combinations(v,k)
                                             if shape(t)[-1]<=18 and shape(t) in witness})],flush=True)
        success=True;break
    if not success:break
sol.delete()
```
