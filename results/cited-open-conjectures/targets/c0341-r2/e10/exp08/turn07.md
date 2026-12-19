```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import defaultdict, deque, Counter
import numpy as np

E = [(u,u^(1<<i)) for u in range(8) for i in range(3) if not(u>>i&1)]
mid = {e:i+8 for i,e in enumerate(E)}
faces = []
for i in range(3):
    a,b = [1<<j for j in range(3) if j!=i]
    for v in (0,1<<i):
        c = [v,v^a,v^a^b,v^b,v]
        faces.append(sum(([u,mid[tuple(sorted((u,w)))]] for u,w in zip(c,c[1:])),[]))

# Global odd-girth filter. Any parity-changing excursion through face F
# with rim endpoints at distance d has length >=9-d by local validity.
# A counterexample to global validity has length <=7, so its return path
# has length <=d-2<=2. Such a return is either wholly in F, or avoids the
# interior of F: a length-two path has only one intermediate vertex.
# Bound the latter case in the graph with every other face saturated by a
# unit-spoke hub. Every external excursion between distinct scaffold
# vertices costs at least two, so this gives a valid distance lower bound.
distpairs = defaultdict(set)
for fi,f in enumerate(faces):
    adj = [set() for _ in range(26)]
    def connect(u,v):
        adj[u].add(v); adj[v].add(u)
    for (u,v),m in mid.items():
        connect(u,m); connect(v,m)
    for j,g in enumerate(faces):
        if j!=fi:
            for v in g: connect(v,20+j)
    for a in range(8):
        D={f[a]:0}; Q=deque([f[a]])
        while Q:
            u=Q.popleft()
            for v in adj[u]:
                if v not in D: D[v]=D[u]+1; Q.append(v)
        for b in range(a+1,8):
            d=min(b-a,8+a-b)
            distpairs[d].add(D[f[b]])
            assert D[f[b]]>d-2
print("rim distance : saturated exterior distances",dict(sorted(distpairs.items())))

def stats_h():
    h=np.indices((5,)*8,dtype=np.int16)+1
    V=np.ones((5,)*8,bool)
    for i,j in combinations(range(8),2):
        l=h[i]+h[j]+min(j-i,8+i-j)
        V &= (l%2==0)|(l>=9)
    bip=np.ones_like(V)
    for i in range(1,8): bip &= ((h[0]+h[i]+i)%2==0)
    assert np.all(~bip|V)
    return int(V.sum()),int(bip.sum())
def stats_t():
    ed=[(0,1),(1,2),(2,3),(3,0),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(4,5)]
    adj=[[] for _ in range(6)]
    for i,(u,v) in enumerate(ed):adj[u].append((v,i));adj[v].append((u,i))
    C=set()
    def dfs(a,b,seen,path):
        for c,i in adj[b]:
            if c==a and len(path)>=2:C.add(tuple(sorted(path+[i])))
            elif c>a and c not in seen:dfs(a,c,seen|{c},path+[i])
    for a in range(6):dfs(a,a,{a},[])
    t=np.indices((5,)*7,dtype=np.int16)+1
    V=np.ones((5,)*7,bool);bip=V.copy()
    for c in C:
        l=sum(2 if i<4 else t[i-4] for i in c)
        V &= (l%2==0)|(l>=9)
        bip &= l%2==0
    return tuple((int(z.sum()),int(w.sum())) for z,w in ((V[...,0],bip[...,0]),(V,bip)))
h,hb=stats_h()
for lab,(t,tb) in zip(("xy=1","xy=1..5"),stats_t()):
    # Labeled cube, ordered length slots, either corner diagonal for T.
    # A bipartite local disk agrees with the unique bipartition on the
    # connected scaffold, so the bipartite count also factors exactly.
    n=h+2*t; b=hb+2*tb
    print(lab,"H/T local admissible and bipartite",(h,hb),(t,tb),
          "global admissible",n**6,"of which nonbipartite",n**6-b**6,flush=True)

# Produce explicit (7:3) witnesses for the ten robust extension tests
# with an independent face-table join, without SAT or linear programming.
K=[s for s in range(128) if s.bit_count()==3]
N={s:[t for t in K if not(s&t)] for s in K}
def sig(r):
    return tuple(sorted(sum(((a>>j)&1)<<i for i,a in enumerate(r)) for j in range(7)))
def walks(r):
    if len(r)==8:
        if not(r[0]&r[-1]): yield r
    else:
        for t in N[r[-1]]:yield from walks(r+(t,))
reps={sig(r):r for r in walks((7,56))}
ss=sorted(reps)
assert len(ss)==79
idx={s:i for i,s in enumerate(ss)}
groups=(0xc000600009cb80070,0x6a63ffe1fa1740051d00)
assert not(groups[0]&groups[1])
rep=[[reps[s] for i,s in enumerate(ss) if g>>i&1] for g in groups]
images=[]
for perm in permutations(range(7)):
    images.append({s:sum(1<<perm[j] for j in range(7) if s>>j&1) for s in K})
catalog=[sorted({tuple(im[a] for a in r) for r in rs for im in images}) for rs in rep]
print("group orbit sizes and labeled rim table sizes:",list(map(len,rep)),list(map(len,catalog)),flush=True)
order=(0,2,4,5,3,1)
fixed=set()
tables=[]
for j in order:
    f=faces[j]
    I=[i for i,v in enumerate(f) if v in fixed]
    J=[i for i,v in enumerate(f) if v not in fixed]
    opts=[defaultdict(list),defaultdict(list)]
    for g in (0,1):
        for r in (catalog[g] if fixed else rep[g]):
            opts[g][tuple(r[i] for i in I)].append(tuple(r[i] for i in J))
    tables.append(([f[i] for i in I],[f[i] for i in J],opts))
    fixed.update(f)
assert len(fixed)==20
def solve(row):
    x=[-1]*20
    def dfs(n):
        if n==6:return tuple(x)
        I,J,T=tables[n]
        for vals in T[row[order[n]]].get(tuple(x[v] for v in I),()):
            for v,a in zip(J,vals):x[v]=a
            z=dfs(n+1)
            if z is not None:return z
        return None
    return dfs(0)
for ns in combinations_with_replacement(range(3),3):
    row=[int(j<n) for n in ns for j in (0,1)]
    x=solve(row)
    assert x is not None and all(a in K for a in x)
    keys=[]
    for f,g in zip(faces,row):
        r=tuple(x[v] for v in f)
        assert all(not(a&b) for a,b in zip(r,r[1:]+r[:1]))
        z=idx[sig(r)]
        assert groups[g]>>z&1
        keys.append(z)
    print("".join(map(str,ns)),"20 masks (2 hex digits each)","".join(f"{a:02x}" for a in x),
          "face indices",keys,flush=True)
```
