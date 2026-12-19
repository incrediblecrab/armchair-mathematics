```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="star-interface-"))
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from random import Random
from pysat.solvers import Solver

def tri(a,b,c): return tuple(sorted((a,b,c)))
def edges(f): return combinations(f,2)

def patch(r,m,b,extra):
    # Glue successive triangles between two opposite paths of a polygon.
    steps=[0]*(m-1)+[1]*(b-1)
    r.shuffle(steps)
    i,j=0,m
    F=set()
    for s in steps:
        if s: F.add(tri(i,j,j+1)); j+=1
        else: F.add(tri(i,i+1,j)); i+=1
    outer=list(range(m))+list(reversed(range(m,m+b)))
    n=m+b
    for _ in range(extra):
        if r.random()<0.45:
            candidates=[(a,b) for a,b in zip(outer,outer[1:]+outer[:1]) if min(a,b)>=m]
            a,b=r.choice(candidates)
            outer.insert(outer.index(a)+1,n)
            F.add(tri(a,b,n))
        else:
            f=r.choice(sorted(F)); F.remove(f)
            F.update(tri(a,b,n) for a,b in edges(f))
        n+=1
    for _ in range(r.randrange(2*n+1)):
        D=defaultdict(list)
        for f in sorted(F):
            for e in edges(f): D[e].append(f)
        cho=[]
        for (a,b),fs in D.items():
            if len(fs)!=2: continue
            c,=set(fs[0])-{a,b}; d,=set(fs[1])-{a,b}
            if max(c,d)<m or tuple(sorted((c,d))) in D: continue
            cho.append((fs,tri(a,c,d),tri(b,c,d)))
        if not cho: break
        fs,x,y=r.choice(cho)
        F.difference_update(fs); F.update((x,y))
    return n,tuple(outer),tuple(sorted(F))

def neighborhood(n,F):
    N=[set() for _ in range(n)]
    for f in F:
        for a,b in edges(f): N[a].add(b); N[b].add(a)
    return N

def hall(N,m):
    U=range(m,len(N)); W=set(range(m))
    d={u:min(3,len(N[u]))-min(3,len(N[u]&W)) for u in U}
    T=[u for u in U if d[u]]
    owner={}
    def aug(u,seen):
        for v in sorted(N[u]-W-seen):
            seen.add(v)
            if v not in owner or aug(owner[v],seen):
                owner[v]=u; return True
        return False
    matched=sum(aug(u,set()) for u in T for _ in range(d[u]))
    deficit=sum(d.values())-matched
    if not deficit: return 0,None
    for k in (2,3,4):
        for s in combinations(T,k):
            if sum(len(N[u])>=4 for u in s)<2: continue
            reach=set.union(*(N[u]-W for u in s))
            if sum(d[u] for u in s)>len(reach):
                if all(sum(d[u] for u in s if u!=v)<=len(set().union(*(N[u]-W for u in s if u!=v))) for v in s):
                    return deficit,s
    return deficit,None

def lit(v,c): return 4*v+c+1
def star_solver(N,m):
    clauses=[]
    for v in range(len(N)):
        z=[lit(v,c) for c in range(4)]
        clauses.append(z)
        clauses.extend([-a,-b] for a,b in combinations(z,2))
    for u in range(m,len(N)):
        for banned in combinations(range(4),min(3,len(N[u]))-1):
            clauses.append([lit(v,c) for v in N[u] for c in range(4) if c not in banned])
    return Solver(name='g4',bootstrap_with=clauses)

@lru_cache(None)
def words(m,proper=True):
    cur=[(0,)]
    for _ in range(1,m):
        cur=[w+(c,) for w in cur for c in range(min(3,max(w)+1)+1) if not proper or c!=w[-1]]
    return tuple(w for w in cur if not proper or w[-1]!=w[0])

@lru_cache(None)
def polys(a,b):
    if b<=a+1: return ((),)
    return tuple(L+R+((a,k,b),) for k in range(a+1,b) for L in polys(a,k) for R in polys(k,b))

@lru_cache(None)
def exterior(m):
    ws=words(m)
    P=[]
    for F in polys(0,m-1):
        mask=sum(1<<j for j,w in enumerate(ws) if all(len({w[a],w[b],w[c]})==3 for a,b,c in F))
        P.append((mask,F))
    return P

def exact(N,m,ws):
    mask=0
    with star_solver(N,m) as sol:
        for j,w in enumerate(ws):
            if sol.solve(assumptions=[lit(i,c) for i,c in enumerate(w)]): mask |= 1<<j
    return mask
'''
(work/"engine.py").write_text(src)
exec(src)
r=Random(174106)
hist=Counter()
records=[]
for idx in range(1500):
    m=r.choice((5,6,7))
    n,O,F=patch(r,m,r.randrange(5,11),r.randrange(1,8))
    N=neighborhood(n,F)
    if any(not (N[v]-set(range(m))) for v in range(m)): continue
    hist['full_interface']+=1
    deficit,small=hall(N,m)
    if not deficit: continue
    hist['failed_matching']+=1
    if small: hist['small_multi_high']+=1
    ws=words(m); A=exact(N,m,ws)
    if A.bit_count()==len(ws): continue
    hist['rejects_proper_cycle_word']+=1
    j=min(range(len(exterior(m))),key=lambda j:(A&exterior(m)[j][0]).bit_count())
    B,cap=exterior(m)[j]
    keep=(A&B).bit_count(); size=B.bit_count()
    if keep<size: hist['cuts_some_exterior']+=1
    if not keep: hist['empty']+=1
    # Keep several distinct star systems for exterior retriangulation.
    records.append((keep/size,not bool(small),A.bit_count()/len(ws),idx,m,n,O,F,deficit,small,A,j,keep,size))
    if not keep: break
records.sort()
import pickle
(work/"scout.pkl").write_bytes(pickle.dumps(records))
print("work",work,"hist",dict(hist),"records",len(records))
for rec in records[:4]:
    rat,_,_,idx,m,n,O,F,d,s,A,j,k,b=rec
    print("sample",idx,"m,n",m,n,"Hall",d,s,"proper-cycle U words",A.bit_count(),"/",len(words(m)),"best intersection",k,"/",b,"exterior",exterior(m)[j][1])
if records:
    print("best outer walk and bounded patch triangles",records[0][6:8])
```
