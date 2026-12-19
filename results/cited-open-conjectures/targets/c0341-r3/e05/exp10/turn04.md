```python
import itertools as it, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
def bit(u,v): return 1 << ix[tuple(sorted((u,v)))]
def boundary(p): return sum(bit(u,v) for u,v in zip(p,p[1:]+p[:1]))
def ids(m): return [i for i in range(30) if m>>i&1]
F = [f for f in it.combinations(range(12),3) if all(G.has_edge(u,v) for u,v in it.combinations(f,2))]
B = list(map(boundary,F))
D = nx.Graph()
for i,j in it.combinations(range(20),2):
    if B[i]&B[j]: D.add_edge(i,j)
def seam(i,j):
    p=nx.shortest_path(D,i,j)
    return sum(B[a]&B[b] for a,b in zip(p,p[1:]))
cs=set()
def dfs(p,t):
    for v in G[p[-1]]:
        z=t+L[bit(v,p[-1]).bit_length()-1]
        if z>7: continue
        if v==p[0] and len(p)>=3 and z%2:
            assert z==7
            cs.add(boundary(p))
        elif v>p[0] and v not in p: dfs(p+[v],z)
for v in G: dfs([v],0)
C=sorted(cs)
sf=[i for i in range(20) if B[i] in cs]
cases=[(f,[seam(*f)]) for f in it.combinations(range(20),2) if not B[f[0]]&B[f[1]]]
cases += [(f,[seam(f[0],f[2]),seam(f[1],f[2])]) for f in it.combinations(sf,3)
          if len(set().union(*(set(F[i]) for i in f)))==9]

# Exact coloring oracle for every repaired base, with one strictness assumption per edge.
s=Solver(name="g4")
add=s.add_clause
x=[[1+7*v+c for c in range(7)] for v in range(12)]
flags=list(range(85,115))
nv=114
def var():
    global nv
    nv+=1
    return nv
for a in x:
    for t in it.combinations(a,4): add([-v for v in t])
    for t in it.combinations(a,5): add(list(t))
for c in range(7): add([x[0][c] if c<3 else -x[0][c]])
for c in range(6):
    eq=var()
    add([eq])
    for a in x:
        v,w=a[c:c+2]
        add([-eq,v,-w])
        ne=var()
        add([-eq,v,w,ne])
        add([-eq,-v,-w,ne])
        eq=ne
for i,(u,v) in enumerate(E):
    l=L[i]
    ys=[]
    for a,b in zip(x[u],x[v]):
        y=var()
        ys.append(y)
        add([-a,-b if l%2 else b,y])
    for extra in (0,1):
        q=l//2+extra
        if q<3:
            for t in it.combinations(ys,q+1):
                add(([] if extra else [-flags[i]])+[-v for v in t])

def color(m,budget):
    s.conf_budget(budget)
    ok=s.solve_limited(assumptions=[v for i,v in enumerate(flags) if not m>>i&1])
    if ok is not True: return ok,None
    model=set(s.get_model())
    a=[sum(1<<c for c,v in enumerate(row) if v in model) for row in x]
    assert all(v.bit_count()==3 for v in a)
    need=0
    for i,(u,v) in enumerate(E):
        r=(a[u]&a[v]).bit_count()
        demand=r if L[i]%2 else 3-r
        assert demand<=L[i]//2+((m>>i)&1)
        if demand>L[i]//2: need |= 1<<i
    return True,(need,a)

# Find a repair hitting all required cycles but not containing the support of
# any coloring already verified. UNSAT certifies the entire face choice.
hitter=Solver(name='g4')
for j,c in enumerate(C):
    hitter.add_clause([-(31+j)]+[1+i for i in ids(c)])
pool={}
stuck={}
done=Counter()
queries=Counter()
last=None
for faces,seams in cases:
    if time.monotonic()-start>257: break
    active=[j for j,c in enumerate(C) if not any((c&t).bit_count()%2 for t in seams)]
    d=2**len(seams)
    while time.monotonic()-start<257:
        if not hitter.solve(assumptions=[31+j for j in active]):
            done[d]+=1
            break
        model=set(hitter.get_model())
        m=sum(1<<i for i in range(30) if 1+i in model)
        for i in ids(m):
            trial=m^(1<<i)
            if all(trial&C[j] for j in active): m=trial
        assert all(m&C[j] for j in active) and not any(k&m==k for k in pool)
        if m in stuck:
            stuck[m][1].append(faces)
            break
        ok,ans=color(m,6000)
        queries[d,str(ok)]+=1
        if ok is not True:
            stuck[m]=[str(ok),[faces]]
            break
        for i in ids(ans[0]):
            if ans[0]>>i&1:
                yes,res=color(ans[0]^(1<<i),300)
                if yes: ans=res
        k,a=ans
        assert k&m==k and k not in pool
        pool[k]=a
        hitter.add_clause([-1-i for i in ids(k)])
        last=(faces,m,k,a)
    if sum(done.values()) in (50,100,150,197):
        print('progress',dict(done),'base certificates',len(pool),'seconds',round(time.monotonic()-start,1),flush=True)

# Recheck each case against the FINAL pool, distinguishing partial search
# from a certificate covering every repair, regardless of its cardinality.
uncovered={2:[],4:[]}
for f,seams in cases:
    active=[31+j for j,c in enumerate(C) if not any((c&t).bit_count()%2 for t in seams)]
    if hitter.solve(assumptions=active):
        model=set(hitter.get_model())
        m=sum(1<<i for i in range(30) if 1+i in model)
        for i in ids(m):
            t=m^(1<<i)
            if all(t&C[j-31] for j in active): m=t
        uncovered[2**len(seams)].append((f,m))
print("sizes of sufficient relaxation supports",sorted(Counter(m.bit_count() for m in pool).items()))
print("color-oracle outcomes",dict(queries),"seconds",round(time.monotonic()-start,2))
for d in (2,4):
    total=sum(2**len(z)==d for f,z in cases)
    print("sheets",d,"universally covered face choices",total-len(uncovered[d]),"/",total,
          "first residuals",uncovered[d][:12])
print("known blockers",[(k,v[0],len(v[1])) for k,v in list(stuck.items())[:12]])
print("last certificate (face IDs, minimal repair mask, sufficient submask, terminal 3-set masks)",last)
print("sufficient submasks for independent coverage audit",sorted(pool) if len(pool)<=1500 else "too many")
```
