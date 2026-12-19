```python
from pathlib import Path
import sys
work = Path("/tmp/square_cap_srg_435n")
sys.path.insert(0,str(work))
src2 = r'''
from cap import *
from itertools import combinations_with_replacement
from functools import reduce

# x_i is the number of two-edge increments over the minimum positive length
# of the prescribed parity. The fixed seam and cap have no variables.
MIN = tuple(1 if t%2 else 2 for t in BASE)
B = tuple((t-b)//2 for t,b in zip(BASE,MIN))
MAX = tuple((11-b)//2 if i in MUT else 0 for i,b in enumerate(MIN))
def lengths(x): return tuple(b+2*t for b,t in zip(MIN,x))

def cycle_constraints():
    adj = [[] for _ in range(12)]
    for i,(u,v) in enumerate(E):
        adj[u].append((v,i)); adj[v].append((u,i))
    constraints = {}
    def dfs(start,u,seen,first,mask,cost):
        for v,i in adj[u]:
            d = cost+MIN[i]
            if d>11: continue
            m = mask | ((1<<i) if i in MUT else 0)
            if v==start and first<u and d%2:
                constraints[m] = max(constraints.get(m,0),(13-d)//2)
            elif v>start and not (seen>>v)&1:
                dfs(start,v,seen|1<<v,first if first>=0 else v,m,d)
    for s in range(12): dfs(s,s,1<<s,-1,0,0)
    out = []
    for m,r in sorted(constraints.items(),key=lambda z:z[0].bit_count()):
        if not any(n&m==n and k>=r for n,k in out):
            out.append((m,r))
    return [(tuple(i for i in MUT if m>>i&1),r) for m,r in out]

CYC = cycle_constraints()
assert all(sum(B[i] for i in c)>=r for c,r in CYC)
def cuts(x):
    return [(c,d) for c,r in CYC if (d:=r-sum(x[i] for i in c))>0]

def minimal_repairs(dec):
    # For the specified multiset of decrements, enumerate every coordinatewise
    # minimal cap of odd girth >=13, with no bound on compensating increments.
    x = list(B)
    for i in dec: x[i] -= 1
    if min(x)<0: return ()
    bad = cuts(x)
    allowed = set(MUT)-set(dec)
    needs = [(tuple(i for i in c if i in allowed and x[i]<MAX[i]),d) for c,d in bad]
    if any(sum(MAX[i]-x[i] for i in c)<d for c,d in needs): return ()
    origins = tuple(x)
    visited,found = set(),set()
    def visit():
        key = tuple(x)
        if key in visited: return
        visited.add(key)
        violations = []
        for c,d in needs:
            if sum(x[i]-origins[i] for i in c)<d:
                poss = tuple(i for i in c if x[i]<MAX[i])
                if not poss: return
                violations.append(poss)
        if not violations:
            # One-step minimality suffices by monotonicity.
            if all(any(i in c and sum(x[j]-origins[j] for j in c)==d for c,d in needs)
                   for i in allowed if x[i]>origins[i]):
                found.add(key)
            return
        for i in min(violations,key=len):
            x[i]+=1; visit(); x[i]-=1
    visit()
    return found

EXT = {}
def ingest():
    for (p,req) in WIT:
        if p not in TRI: continue
        rr=EXT.setdefault(p,set())
        if not any(le(a,req) for a in rr):
            rr.difference_update([a for a in rr if le(req,a)])
            rr.add(req)

def quickpoly(L):
    L = canon(L)
    oracle = None
    for p,n in [((0,0),(-1,-1)),((1,0),(1,0)),((0,1),(0,1))]:
        if any(le(req,L) for req in EXT.get(p,())): continue
        if oracle is None: oracle = Oracle(L)
        q = oracle.support(n)
        ingest()
        if p!=q:
            P=polygon(L); ingest()
            return P
    return TRI

def decs(n):
    for d in combinations_with_replacement([i for i in MUT if B[i]],n):
        if all(d.count(i)<=B[i] for i in set(d)): yield d

def min_shell(n):
    profiles,repairs,classes = Counter(),Counter(),Counter()
    example = {}
    for d in decs(n):
        xx=minimal_repairs(d)
        repairs[len(xx)] += 1
        for x in xx:
            L=lengths(x)
            og,sig=capmetric(L)
            assert og>=13
            P=quickpoly(L)
            profiles[P]+=1
            classes[og,sig,P]+=1
            example.setdefault(P,L)
    print('decrement units',n,'multisets',sum(repairs.values()),'no repair',repairs[0],
          'minimal repaired caps',sum(profiles.values()),'distinct polygons',len(profiles),
          'LP',stats['LP'],'extreme witness counts',[len(EXT.get(p,())) for p in TRI],flush=True)
    for P,num in profiles.most_common(8):
        print('  ',num,fmt(P),'example',example[P],flush=True)
    return classes,example

def paircounts(classes):
    co=Counter()
    for (a,s,P),m in classes.items():
        for (b,t,Q),n in classes.items():
            co[min(a,b,cross_odd(s,t)),bool(meet(P,swap(Q)))]+=m*n
    return sorted(co.items())
'''
(work/"moves.py").write_text(src2,encoding="ascii")
from moves import *
import pickle
print('nonredundant simple odd cycle constraints:',len(CYC),'by RHS:',Counter(r for _,r in CYC),flush=True)
allclasses=Counter()
for n in range(3):
    cl,ex=min_shell(n)
    allclasses.update(cl)
print('ordered pairs of minimal caps for <=2 decrement units:',paircounts(allclasses),flush=True)
with (work/"near2.pkl").open("wb") as f: pickle.dump((allclasses,WIT,POLY,EXT),f)
```
