```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Solver

start = monotonic()
def sq(n): return n >= 0 and isqrt(n)**2 == n

@lru_cache(maxsize=90000)
def norm(w):
    g = gcd(*w)
    w = tuple(x//g for x in w)
    return min(w, tuple(w[-1]-x for x in w[::-1]))
def shape(v): return norm(tuple(x-v[0] for x in v))
def places(s):
    for w in sorted({s, tuple(s[-1]-x for x in s[::-1])}):
        for h in range(1,56//w[-1]+1):
            for j in range(57-h*w[-1]):
                yield tuple(j+h*x for x in w)

# Certify positive rank rather than relying on a list of rank-zero shapes.
def infinite(b,c,d,x,y,z):
    p=1009
    A=(b*c+b*d+c*d)%p
    B=b*c*d*(b+c+d)%p
    v=pow(z,-1,p)
    P=(x*v*v%p,y*v**3%p)
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P; u,v=Q
        if x==u and (y+v)%p==0:return None
        m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==u
           else (v-y)*pow(u-x,-1,p))%p
        t=(m*m-A-x-u)%p
        return t,(m*(x-t)-y)%p
    D=add(P,P); H=add(D,D)
    return add(D,H) is not None and add(H,H) is not None

positive={}
blocked=set()
for b,c,d in combinations(range(1,57),3):
    s=(0,b,c,d)
    if shape(s)!=s:continue
    if infinite(b,c,d,0,b*c*d,1):
        positive[s]=(0,b*c*d,1);continue
    for z in (1,2,3):
        e,f,g=(-c*d*z*z,-b*d*z*z,-b*c*z*z)
        for low,high in ((e+1,f),(g+1,20001)):
            for x in range(low,high):
                n=(x-e)*(x-f)*(x-g)
                if sq(n) and gcd(x,z)==1 and infinite(b,c,d,x,isqrt(n),z):
                    positive[s]=(x,isqrt(n),z);break
            if s in positive:break
        if s in positive:break
    else:blocked.add(s)

# Exact projective invariant: real projectivities preserve or reverse cyclic
# order. In each ordering normalize the first three points to infinity,0,1.
def frames(w):
    for v in (w,w[::-1]):
        for i in range(len(v)):
            t=v[i:]+v[:i]
            a,b,c=t[:3]
            out=[]
            for x in t[3:]:
                n=(x-b)*(c-a); d=(x-a)*(c-b); g=gcd(n,d)
                if d<0:g=-g
                out.extend((n//g,d//g))
            yield tuple(out)
@lru_cache(maxsize=80000)
def projective(w):
    f=list(frames(w))
    return min(f),len(f)//len(set(f))
sources=((0,1,4,5,6,14),(0,1,12,22,51,53))
sourcekeys={projective(s)[0] for s in sources}
blocked.update(shape(s) for s in sources+((0,6,13,15,16,18),(0,3,4,10,13),
                                         (0,1,3,8,46,51,53,54)))

base=CardEnc.equals(list(range(1,58)),bound=13,top_id=57)
sol=Solver(name="cadical195",bootstrap_with=base.clauses)
sol.add_clause([1])
for s in sorted(blocked):
    for w in places(s): sol.add_clause([-1-i for i in w])
top=base.nv
def atmost(v,cap,guard=None):
    global top
    if len(v)<=cap:return
    e=CardEnc.atmost(v,bound=cap,top_id=top)
    top=e.nv
    if guard is None:sol.append_formula(e.clauses)
    else:
        for c in e.clauses:sol.add_clause([-guard]+c)

# If a 13-mask occupies <=5 classes mod p and each contains <=4 hits,
# no sextuple in it is projectively equivalent to six branch points with
# distinct reductions in P^1(F_p). Indeed an integral primitive matrix
# reducing to rank one maps all but at most one distinct residue to one
# residue; an invertible reduction preserves distinctness. This covers
# reciprocal placements without needing to know their individual shapes.
guards={}
for p in (7,11,13,17,19):
    top+=1;guard=guards[p]=top
    used=[]
    for r in range(p):
        top+=1;u=top;used.append(u)
        line=[i+1 for i in range(r,57,p)]
        for x in line:sol.add_clause([-guard,-x,u])
        atmost(line,4,guard)
    atmost(used,5,guard)

bench=[sum(sq(1+24*i) for i in range(n)) for n in range(55)]
bounds={}
for h in range(1,12):
    for r in range(h):
        line=tuple(range(r,57,h))
        for cap in sorted(set(bench[6:])):
            n=min(len(line),max(i for i in range(6,55) if bench[i]==cap))
            if n>cap:
                for j in range(len(line)-n+1):
                    w=line[j:j+n]
                    bounds[w]=min(bounds.get(w,57),cap)
for w,cap in bounds.items():
    if len(w)<=18:atmost([1+i for i in w],cap)

# These extra residue constraints are search priorities, not necessary
# conditions on a winning progression. UNSAT under them proves no bound.
def find(primes,budget):
    for _ in range(300):
        if monotonic()-start>252:return "time",None
        sol.conf_budget(budget)
        ans=sol.solve_limited(assumptions=[guards[p] for p in primes])
        if ans is not True:return ("UNSAT" if ans is False else "budget"),None
        v=tuple(sorted(x-1 for x in sol.get_model() if 1<=x<=57)); V=set(v)
        cuts=[(w,c) for w,c in bounds.items() if len(V.intersection(w))>c]
        if cuts:
            for w,c in cuts:atmost([i+1 for i in w],c)
            continue
        sex=Counter(shape(t) for t in combinations(v,6))
        bad=[s for s in sex if projective(s)[0] in sourcekeys]
        if bad:
            # Search-only: an arbitrary projectivity need not preserve the
            # untwisted list or the square conditions. Avoid the whole orbit.
            for s in bad:
                for w in places(s):sol.add_clause([-i-1 for i in w])
            continue
        qs=Counter(shape(t) for t in combinations(v,4))
        assert len(v)==13 and v[0]==0 and sum(qs.values())==715 and qs.keys()<=positive.keys()
        residues={p:sorted(Counter(i%p for i in v).items()) for p in primes}
        assert all(len(rr)<=5 and max(n for r,n in rr)<=4 for rr in residues.values())
        print("SURVIVOR",v,"protected primes",primes,"residue multiplicities",residues,
              "quartet shapes",len(qs),"sextuples in named projective orbits",0,
              "sextuple placements with nontrivial projective stabilizer",
              sum(n for s,n in sex.items() if projective(s)[1]>1),flush=True)
        print("Non-basepoint positive-rank certificates",
              [(s[1:],*positive[s]) for s in sorted(qs) if positive[s][0]!=0],flush=True)
        return "SAT",v
    return "iteration limit",None

best=()
for ps in ((7,11),(7,),(11,),(7,11,13),(7,11,17),(7,11,19),(7,13),(11,13)):
    if set(ps)<=set(best):continue
    status,v=find(ps,180000)
    print("Search",ps,status,"elapsed",round(monotonic()-start,1),flush=True)
    if v and len(ps)>len(best):best=ps
    if len(best)>=3 or monotonic()-start>252:break
sol.delete()
```
