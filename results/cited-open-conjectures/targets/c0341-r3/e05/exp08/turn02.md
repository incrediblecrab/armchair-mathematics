```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
pal = [s for s in range(128) if s.bit_count()==3]
def ok(l,r):
    return r <= l//2 if l%2 else 3-r <= l//2
R = {l:[sum(1<<j for j,t in enumerate(pal) if ok(l,(s&t).bit_count()))
        for s in pal] for l in range(1,10)}
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def image(s,relation):
    z=0
    for i in bits(s): z |= relation[i]
    return z

# Segments: lower-a, b-upper, a-y, a-z, b-y, b-z, y-z.
# Cap the number of repairs on each segment at one. This can only
# strengthen coloring constraints, and does not resurrect a 7-cycle.
local=Counter()
for flags in it.product(range(2),repeat=7):
    h,t,ay,az,by,bz,p=flags
    if not (p or ((ay or az) and (by or bz))): continue
    Q=[]
    for a in range(35):
        row=0
        for b in range(35):
            Y=R[1+2*ay][a]&R[1+2*by][b]
            Z=R[1+2*az][a]&R[1+2*bz][b]
            if image(Y,R[5+2*p])&Z: row |= 1<<b
        Q.append(row)
    result=image(image(R[1+2*h][0],Q),R[2+2*t])
    # Either one original five-edge route is intact, or both are hit.
    changed=bool(h or t or ((ay or by) and (az or bz)))
    need=R[5+2*changed][0]
    local[changed,not bool(need&~result)]+=1
print("local configurations (both five-edge routes hit, required relation extends):",dict(local),flush=True)
assert all(success for changed,success in local)

# A global 7-cycle following the original core survives unless at
# least one traversed path has ALL its original shortest routes hit.
adj=[[] for v in range(12)]
for i,(u,v) in enumerate(E):
    adj[u].append((v,i)); adj[v].append((u,i))
cycles=[]
def dfs(s,u,seen,used,d):
    for v,i in adj[u]:
        nd=d+L[i]
        if nd>7: continue
        if v==s and nd==7 and len(used)>=2 and used[0]<i:
            cycles.append(sum(1<<j for j in used+[i]))
        elif v>s and v not in seen:
            dfs(s,v,seen|{v},used+[i],nd)
for s in range(12): dfs(s,s,{s},[],0)
M={0}
for C in sorted(cycles,key=int.bit_count):
    good={m for m in M if m&C}
    add={m|(1<<i) for m in M if not m&C for i in bits(C)}
    for m in sorted(add,key=int.bit_count):
        # Before adding the new clause each parent was minimal. A strict
        # subset surviving from the old good family differs from m by
        # potentially several bits, so test minimality by private clauses.
        if all(any((m&c)==1<<j for c in cycles) for j in bits(m)):
            good.add(m)
        elif not any((g&m)==g for g in good):
            good.add(m)
    M=good
assert all(all(m&c for c in cycles) and
           all(any((m&c)==1<<i for c in cycles) for i in bits(m)) for m in M)
print("base cycles and minimal effective repairs:",len(cycles),len(M),sorted(Counter(m.bit_count() for m in M).items()),flush=True)

# Incremental (7:3)-coloring SAT. x(v,j) is incidence of one color.
# For each edge, seven AND bits encode its endpoint intersection.
color=Solver(name="glucose4")
def x(v,j): return 1+7*v+j
def bound(l,yy,gate):
    if l%2:
        for S in it.combinations(yy,l//2+1):
            color.add_clause(gate+[-s for s in S])
    else:
        for S in it.combinations(yy,7-(3-l//2)+1):
            color.add_clause(gate+list(S))
for v in range(12):
    xx=[x(v,j) for j in range(7)]
    for S in it.combinations(xx,4): color.add_clause([-s for s in S])
    for S in it.combinations(xx,5): color.add_clause(list(S))
for j in range(7): color.add_clause([x(0,j) if j<3 else -x(0,j)])
for i,((u,v),l) in enumerate(zip(E,L)):
    yy=[]
    for j in range(7):
        a,b=x(u,j),x(v,j); z=85+7*i+j
        yy.append(z)
        for c in ([-z,a],[-z,b],[z,-a,-b]): color.add_clause(c)
    bound(l,yy,[295+i])
    bound(l+2,yy,[])
start=time.monotonic()
remaining=set(M)
wins=0; fails=[]; sample=None
while remaining and time.monotonic()-start<140:
    m=min(remaining,key=lambda n:(n.bit_count(),n))
    if color.solve(assumptions=[-(295+i) for i in range(30) if not m>>i&1]):
        model=set(color.get_model())
        V=[sum(1<<j for j in range(7) if x(v,j) in model) for v in range(12)]
        need=sum(1<<i for i,((u,v),l) in enumerate(zip(E,L))
                 if not ok(l,(V[u]&V[v]).bit_count()))
        assert need&~m==0
        assert all(ok(l+2*((need>>i)&1),(V[u]&V[v]).bit_count())
                   for i,((u,v),l) in enumerate(zip(E,L)))
        remaining={n for n in remaining if need&~n}
        wins+=1
        if sample is None: sample=(list(bits(need)),V)
    else:
        remaining.remove(m); fails.append(m)
print("effective repairs certified colorable, coloring templates, SAT failures, untested:",
      len(M)-len(fails)-len(remaining),wins,len(fails),len(remaining))
print("sample template (required increments, terminal color masks):",sample)
print("first failed profiles:",fails[:15])
```
