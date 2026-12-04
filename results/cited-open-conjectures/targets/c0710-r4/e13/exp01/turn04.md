```python
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, isqrt
from random import Random
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Solver

start = monotonic()
rng = Random(571319)
def sq(n): return n >= 0 and isqrt(n)**2 == n

@lru_cache(maxsize=250000)
def norm(w):
    g = gcd(*w)
    w = tuple(x//g for x in w)
    return min(w, tuple(w[-1]-x for x in w[::-1]))
def shape(v): return norm(tuple(x-v[0] for x in v))
def places(s):
    for w in sorted({s, tuple(s[-1]-x for x in s[::-1])}):
        for h in range(1, 56//w[-1]+1):
            for j in range(57-h*w[-1]):
                yield tuple(j+h*x for x in w)

# A table entry is positive evidence only, not a purported complete point list.
windows = {}
for q in range(1,1801):
    groups = defaultdict(list)
    for r in range(1,q+1):
        if gcd(r,q)==1: groups[r*r%q].append(r)
    for rs in groups.values():
        roots = [r+k*q for k in range(8) for r in rs]
        j = 0
        for i,r in enumerate(roots):
            j = max(j,i+1)
            while j<len(roots) and roots[j]**2-r*r<=56*q: j+=1
            if j-i>=5:
                v = tuple((t*t-r*r)//q for t in roots[i:j])
                windows.setdefault(v,(r*r,q))
witness = {}
for w,(a,q) in windows.items():
    for k in (5,6):
        for t in combinations(w[1:],k-1):
            v = (0,)+t
            s = shape(v)
            if s not in witness:
                g = gcd(*v)
                if tuple(x//g for x in v)==s:
                    A,Q = a,q*g
                else:
                    A,Q = a+q*v[-1],-q*g
                assert Q and all(sq(A+Q*x) for x in s)
                witness[s]=(A,Q)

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
excluded4=set()
for b,c,d in combinations(range(1,57),3):
    s=(0,b,c,d)
    if shape(s)!=s:continue
    if infinite(b,c,d,0,b*c*d,1):
        positive[s]=(0,b*c*d,1)
        continue
    for z in (1,2,3):
        e,f,g=(-c*d*z*z,-b*d*z*z,-b*c*z*z)
        for low,high in ((e+1,f),(g+1,20001)):
            for x in range(low,high):
                n=(x-e)*(x-f)*(x-g)
                if sq(n) and gcd(x,z)==1 and infinite(b,c,d,x,isqrt(n),z):
                    positive[s]=(x,isqrt(n),z)
                    break
            if s in positive:break
        if s in positive:break
    else:excluded4.add(s)

explicit={shape(s) for s in [(0,1,4,5,6,14),(0,6,13,15,16,18),
                              (0,1,12,22,51,53),(0,3,4,10,13),
                              (0,1,3,8,46,51,53,54)]}
base=CardEnc.equals(list(range(1,58)),bound=13,top_id=57)
sol=Solver(name="cadical195",bootstrap_with=base.clauses)
sol.add_clause([1])
# Consistent with the reported Q(54)=12; never used for an UNSAT claim.
sol.add_clause([55,56,57])
blocked=set()
def block(s):
    if s in blocked:return 0
    blocked.add(s)
    n=0
    for v in places(s):
        sol.add_clause([-1-i for i in v]);n+=1
    return n
for s in sorted(excluded4|explicit):block(s)

# Retain a maximal window for each relevant cardinality bound, including
# shortened terminal windows on a residue class. Exact-integer verification
# of these bounds is performed on each result.
bench=[sum(sq(1+24*i) for i in range(n)) for n in range(55)]
bounds={}
for h in range(1,12):
    for residue in range(h):
        line=tuple(range(residue,57,h))
        for cap in sorted(set(bench[6:])):
            n=min(len(line),max(j for j in range(6,55) if bench[j]==cap))
            if n<=cap:continue
            for j in range(len(line)-n+1):
                v=line[j:j+n]
                bounds[v]=min(cap,bounds.get(v,57))
top=base.nv
for v,cap in bounds.items():
    # The sparse long-window caps can be installed lazily.
    if len(v)>20:continue
    enc=CardEnc.atmost([i+1 for i in v],bound=cap,top_id=top)
    sol.append_formula(enc.clauses);top=enc.nv

# Seeds accelerate model finding; no benchmark-overlap constraint is added.
# An unrestricted pass is interleaved with the seeded calls.
seeds=[]
for t in combinations(range(1,19),4):
    v=(0,)+t
    if shape(v) in witness and all(shape(u) in positive for u in combinations(v,4)):
        seeds.append(v)
rng.shuffle(seeds)
print("Actual five/six witnesses:",Counter(map(len,witness)),
      "positive-rank quartets:",len(positive),"left-window search seeds:",len(seeds),flush=True)

best=None
for l5,l6 in ((18,18),(20,22),(22,26),(24,30),(28,36)):
    added=Counter()
    for k,L in ((5,l5),(6,l6)):
        for t in combinations(range(1,L+1),k-1):
            s=(0,)+t
            if shape(s)!=s or s in witness or s in blocked:continue
            # A larger clause is redundant when a proper subset is already blocked.
            if any(shape(v) in blocked for v in combinations(s,4)):continue
            if k==6 and any(shape(v) in blocked for v in combinations(s,5)):continue
            added[k]+=block(s)
    print("Tier",l5,l6,"new nonredundant auxiliary placement clauses",dict(added),
          "elapsed",round(monotonic()-start,1),flush=True)
    found=False
    for j in range(4*len(seeds)+1):
        if monotonic()-start>252:break
        if j%9==0:
            assumptions=[]
        else:
            seed=seeds[(j//3)%len(seeds)]
            endpoint=(54,55,56)[j%3]
            assumptions=[i+1 for i in seed]+[endpoint+1]
        sol.conf_budget(18000 if not assumptions else 2500)
        ans=sol.solve_limited(assumptions=assumptions)
        if ans is False and not assumptions:
            print("Auxiliary witness restrictions UNSAT; not a square-progression exclusion.",flush=True)
            break
        if ans is not True:continue
        v=tuple(sorted(x-1 for x in sol.get_model() if 1<=x<=57))
        V=set(v)
        cuts=[(w,c) for w,c in bounds.items() if len(V.intersection(w))>c]
        if cuts:
            for w,c in cuts:
                enc=CardEnc.atmost([i+1 for i in w],bound=c,top_id=top)
                sol.append_formula(enc.clauses);top=enc.nv
            continue
        quads={shape(t) for t in combinations(v,4)}
        assert quads<=positive.keys()
        assert all(not set(w)<=V for s in explicit for w in places(s))
        checks={}
        for k,L in ((5,l5),(6,l6)):
            ss=[shape(t) for t in combinations(v,k) if shape(t)[-1]<=L]
            assert all(s in witness for s in ss)
            checks[k]=(len(ss),len(set(ss)))
        print("SURVIVOR",v,"quartet shapes",len(quads),"short placement/distinct counts",checks,
              "benchmark overlap",len(V.intersection(i for i in range(57) if sq(1+24*i))),flush=True)
        print("Non-basepoint quartet certificates",
              [(s[1:],positive[s]) for s in sorted(quads) if positive[s][0]!=0],flush=True)
        print("Local square witnesses (shape, initial term, signed step)",
              [(s,*witness[s]) for k,L in ((5,l5),(6,l6))
               for s in sorted({shape(t) for t in combinations(v,k) if shape(t)[-1]<=L})],flush=True)
        best=v;found=True;break
    if not found:break
sol.delete()
print("Best survivor in this run:",best,flush=True)
```
