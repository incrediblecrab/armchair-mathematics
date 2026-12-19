```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import lcm
from threading import Timer
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Glucose4

def pair(a,b):
    return tuple(sorted((a,b)))

def cross(e,f):
    a,b=e
    c,d=f
    return a<c<b<d or c<a<d<b

def planar(C):
    adj=[[] for _ in C]
    for i,j in combinations(range(len(C)),2):
        if cross(C[i],C[j]):
            adj[i].append(j)
            adj[j].append(i)
    colors={}
    for i in range(len(C)):
        if i not in colors:
            colors[i]=0
            todo=[i]
            while todo:
                u=todo.pop()
                for v in adj[u]:
                    if v not in colors:
                        colors[v]=1-colors[u]
                        todo.append(v)
                    elif colors[v]==colors[u]:
                        return False
    return True

def sets(n,r):
    return np.fromiter((sum(1<<(j+x) for j,x in enumerate(z))
                        for z in combinations(range(n-r+1),r)
                        if not (z[0]==0 and z[-1]==n-r)),dtype=np.int64)

def mask(e):
    return (1<<e[0])|(1<<e[1])

def survivors(S,C):
    for e in C:
        b=mask(e)
        S=S[S&b!=b]
    return S

def configurations(n,C):
    free=set(range(n)).difference(v for e in C for v in e)
    ps=[e for e in combinations(sorted(free),2)
        if e[1]-e[0] not in (1,n-1) and planar(C+(e,))]
    mixed=[(e,f) for e,f in combinations(ps,2)
           if not mask(e)&mask(f) and planar(C+(e,f))]
    return ps,mixed

def certify(n,k,C,ps,mixed):
    S=survivors(sets(n,k),C)
    assert len(S) and not len(survivors(sets(n,k+1),C))
    if n==29:
        S=np.concatenate((S,survivors(sets(n,k-1),C)))
    A=np.array([np.ones(len(S))]+[(S>>v)&1 for v in range(n)],dtype=np.int8)
    def run(lo,hi):
        es=lo+hi
        U=np.array([(S&mask(e))==mask(e) for e in es],dtype=np.int8).reshape((len(es),len(S)))
        U[:len(lo)] *= -1
        z=linprog(np.zeros(len(S)),A_eq=A,b_eq=[8]+[3]*n,
                  A_ub=U if es else None,b_ub=[-1]*len(lo)+[2]*len(hi) if es else None,
                  method="highs-ds")
        if not z.success:
            return None
        J=np.flatnonzero(z.x>1e-9)
        q=[Fraction(float(z.x[j])).limit_denominator(10**7) for j in J]
        D=lcm(*(x.denominator for x in q))
        supp=[(int(S[j]),x.numerator*(D//x.denominator)) for j,x in zip(J,q)]
        if (not all(w>0 for s,w in supp) or sum(w for s,w in supp)!=8*D
            or any(sum(w for s,w in supp if s>>v&1)!=3*D for v in range(n))):
            return None
        ts={e:sum(w for s,w in supp if s&mask(e)==mask(e)) for e in set(es)}
        if not all(ts[e]>=D for e in lo) or not all(ts[e]<=2*D for e in hi):
            return None
        return 8*D,supp,ts
    z=run(ps,ps)
    if z:
        return "universal",z
    verified=0
    for e,f in mixed:
        for lo,hi in ((e,f),(f,e)):
            if run([lo],[hi]) is None:
                return "unresolved",(C,lo,hi)
            verified+=1
    return "separate",verified

# Exhaust all C24 hosts with rotation by eight and >=4 free ports.
n=24
bad=sets(n,10)
full=(1<<len(bad))-1
orb=[]
for a,b in combinations(range(8),2):
    for j in range(3):
        O=tuple(sorted(pair((a+8*i)%n,(b+8*(j+i))%n) for i in range(3)))
        if any(min(y-x,n-y+x)<3 for x,y in O):
            continue
        hit=np.zeros(len(bad),dtype=bool)
        for e in O:
            hit |= (bad&mask(e))==mask(e)
        orb.append((O,(1<<a)|(1<<b),int.from_bytes(np.packbits(hit,bitorder="little").tobytes(),"little")))
stats=Counter()
representatives={}
def visit(i,C,used,left):
    if not left:
        if planar(C) and len(survivors(sets(24,9),C)):
            P,M=configurations(24,C)
            stats[len(C),len(P),len(M)]+=1
            key=min(tuple(sorted(pair((t+h*a)%24,(t+h*b)%24) for a,b in C))
                    for t in range(24) for h in (1,-1))
            representatives[key]=1
    if used.bit_count()==6:
        return
    for j in range(i,len(orb)):
        O,u,hit=orb[j]
        if not u&used:
            visit(j+1,C+O,used|u,left&~hit)
visit(0,(),0,full)
print("C24 rotation-eight, >=4 free, labeled (chords,individual nonedges,disjoint drawable pairs):",
      dict(stats),"dihedral classes",len(representatives),flush=True)
for C in representatives:
    P,M=configurations(24,C)
    r,z=certify(24,9,C,P,M)
    print("C24",C,r,(z[0],len(z[1])) if r=="universal" else z,flush=True)

# C29, reflection fixing vertex 0. Require a nonedge pair and its distinct,
# endpoint-disjoint reflection to be simultaneously drawable. Select one as
# short and the other as long; these extra chords are NOT used to bound alpha.
n=29
ref=lambda e:pair((-e[0])%n,(-e[1])%n)
edges=[e for e in combinations(range(n),2) if min(e[1]-e[0],n-e[1]+e[0])>=2]
O=sorted({tuple(sorted({e,ref(e)})) for e in edges})
O=[o for o in O if len({v for e in o for v in e})==2*len(o)]
N=len(O)
owner={e:i+1 for i,o in enumerate(O) for e in o}
page={e:3*N+j+1 for j,e in enumerate(owner)}
# i = host orbit, N+i = path orbit, 2N+i = union of both
F=[]
for i,o in enumerate(O,1):
    F.extend(([-i,2*N+i],[-N-i,2*N+i],[-2*N-i,i,N+i],[-i,-N-i]))
    if any(min(b-a,n-b+a)<3 for a,b in o):
        F.append([-i])
    if len(o)!=2:
        F.append([-N-i])
for v in range(n):
    inc={2*N+owner[e] for e in owner if v in e}
    F.extend([-i,-j] for i,j in combinations(inc,2))
for e,f in combinations(owner,2):
    if cross(e,f):
        i,j=2*N+owner[e],2*N+owner[f]
        F.extend(([-i,-j,page[e],page[f]],[-i,-j,-page[e],-page[f]]))
pathvars=[N+i for i,o in enumerate(O,1) if len(o)==2]
F.append(pathvars)
F.extend([-i,-j] for i,j in combinations(pathvars,2))
bad=sets(n,12)
Sclauses=set()
legal={e:i for e,i in owner.items() if min(e[1]-e[0],n-e[1]+e[0])>=3}
for s0 in bad:
    s=int(s0)
    vs=[v for v in range(n) if s>>v&1]
    Sclauses.add(tuple(sorted({legal[e] for e in combinations(vs,2) if e in legal})))
F.extend(Sclauses)
print("C29 reflected path-orbit search:",len(O),"orbits,",len(Sclauses),
      "distinct independence clauses",flush=True)
seen=[]
with Glucose4(bootstrap_with=F) as solver:
    timer=Timer(150,solver.interrupt)
    timer.start()
    try:
        while len(seen)<12:
            ok=solver.solve_limited(expect_interrupt=True)
            if ok is not True:
                print("C29 SAT search","exhaustive UNSAT" if ok is False else "time limit",
                      "after",len(seen),"hosts",flush=True)
                break
            pos={i for i in solver.get_model() if i>0}
            C=tuple(sorted(e for i,o in enumerate(O,1) if i in pos for e in o))
            extra=next(o for i,o in enumerate(O,1) if N+i in pos)
            assert planar(C+extra) and not len(survivors(bad,C))
            seen.append(C)
            print("found",len(seen),"chords",C,"marked",extra,flush=True)
            solver.add_clause([-i if i in pos else i for i in range(1,N+1)])
    finally:
        timer.cancel()
        timer.join()
for C in seen:
    P,M=configurations(29,C)
    r,z=certify(29,11,C,P,M)
    print("C29",len(P),len(M),r,(z[0],len(z[1])) if r=="universal" else z,flush=True)
    if C==seen[0] and r=="universal":
        print("first exact witness",z,flush=True)
```
