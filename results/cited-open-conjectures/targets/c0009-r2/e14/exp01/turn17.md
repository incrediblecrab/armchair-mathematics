```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Search across all 121 remaining eleven-type profiles at once. Distance d
# allows deletion of d letters from the reference word and insertion of any
# d letters anywhere, including across the middle cut. It does not fix a
# clique projection, a half multiset, or the identities of the moved letters.
start = monotonic()
seed = (4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5)
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
A = nx.to_numpy_array(G, nodelist=range(11), dtype=np.int16)
cl = list(nx.find_cliques(nx.complement(G)))
ranges = [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
W = np.array(list(product(*(range(a,b+1) for a,b in ranges))),np.int16)
W = W[W.sum(1)==32]
D = W@A
H = (D==13).astype(np.int16)
keep = (D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
for c in cl: keep &= W[:,c].sum(1)<=13
aut = [tuple(f[i] for i in range(11))
       for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def orbit(w):
    return {tuple(w[i] for i in p) for p in aut}
canonical = sorted({min(orbit(tuple(map(int,w)))) for w in W[keep]})
assert len(canonical)==121
profiles = sorted(set().union(*(orbit(w) for w in canonical)))
ws = tuple(seed.count(t) for t in range(11))
md = [min(sum(max(0,a-b) for a,b in zip(ws,q)) for q in orbit(w)) for w in canonical]
print("Canonical graphs by minimum possible deletion distance up to quotient relabeling:",
      dict(sorted(Counter(md).items())),flush=True)

s = Solver(name="cadical195")
nv = 0
def new():
    global nv
    nv += 1
    return nv
T = new()
s.add_clause([T])
def add(c):
    if T in c:return
    q=set(c);q.discard(-T)
    if not any(-a in q for a in q):s.add_clause(sorted(q))
def join(z,a,b,c):  # z iff a or (b and c)
    add([-a,z]);add([-b,-c,z]);add([-z,a,b]);add([-z,a,c])

X = [[new() for t in range(11)] for j in range(32)]
for row in X:
    add(row)
    for a,b in combinations(row,2):add([-a,-b])
B = {}
for i,j in combinations(range(32),2):
    b = B[i,j] = B[j,i] = new()
    for t in range(11):
        add([-X[i][t],-b]+[X[j][u] for u in G[t]])
        add([-X[i][t],b]+[X[j][u] for u in range(11) if u not in G[t]])

count = []
for t in range(11):
    mx = max(w[t] for w in profiles)
    v = [T]+[-T]*(mx+1)
    for i in range(32):
        u = [T]
        for k in range(1,mx+2):
            z = new() if k<=i+1 else -T
            join(z,v[k],X[i][t],v[k-1]);u.append(z)
        v=u
    add([-v[mx+1]])
    count.append(v)
sels=[]
for w in profiles:
    e=new();sels.append(e)
    for t,k in enumerate(w):
        add([-e,count[t][k]]);add([-e,-count[t][k+1]])
add(sels)

@lru_cache(None)
def align(i,j,h):
    # At least i-h letters of seed[:i] embed into the first j positions.
    if h<0 or i-h>j:return -T
    if i<=h:return T
    a,b,c=align(i,j-1,h),align(i-1,j,h-1),align(i-1,j-1,h)
    x=X[j-1][seed[i-1]]
    z=new()
    add([-a,z]);add([-b,z]);add([-c,-x,z])
    add([-z,a,b,c]);add([-z,a,b,x])
    return z
guards=[align(32,32,d) for d in range(11)]

def measure(v):
    L,R={},{}
    for j in range(32):
        L[j,j]=R[j,j]=1
        for i in reversed(range(j)):
            x,y=R[i,j-1],L[i+1,j]
            L[i,j],R[i,j]=(y,x) if A[v[i],v[j]] else (max(y,x+1),max(x,y+1))
    return max(L.values()),max(R.values())

def violations(v,limit):
    @lru_cache(None)
    def length(i,j):
        if A[v[i],v[j]]:return 0
        return max([2]+[1+length(j,k) for k in range(min(i,j)+1,max(i,j))])
    paths=[]
    def visit(path):
        i,j=path[-2:]
        if len(path)==14:
            paths.append(path);return
        for k in range(min(i,j)+1,max(i,j)):
            if len(paths)>=limit:return
            if length(j,k)>=15-len(path)+1:visit(path+(k,))
    for span in range(31,0,-1):
        for i in range(32-span):
            j=i+span
            for u,vv in ((i,j),(j,i)):
                if len(paths)<limit and length(u,vv)>=14:visit((u,vv))
    return paths

def lcs(a,b):
    v=[0]*(len(b)+1)
    for t in a:
        u=[0]
        for j,q in enumerate(b):
            u.append(max(v[j+1],u[-1],v[j]+(t==q)))
        v=u
    return v[-1]

tour=tuple(x for j in range(7) for x in (j,13-j))
def local_checks(v):
    checks=bad=0
    for c in cl:
        C=[i for i,t in enumerate(v) if t in c]
        if len(C)!=13:continue
        for j in set(range(32)).difference(C):
            z=sorted(C+[j])
            for seq in (tour,tuple(13-x for x in tour)):
                checks+=1
                bad+=not any(A[v[z[a]],v[z[b]]] for a,b in zip(seq,seq[1:]))
    return checks,bad

# Independently verify the positive edit-ball model and all seed violations.
ass=[X[i][t] for i,t in enumerate(seed)]
assert s.solve(assumptions=ass+[guards[0]])
vp=violations(seed,10000)
assert Counter(p[0]>p[1] for p in vp)=={True:29,False:47}
assert measure(seed)==(14,14) and local_checks(seed)==(76,0)
known=set()
def block(paths):
    for p in paths:
        c=tuple(sorted(B[i,j] for i,j in zip(p,p[1:])))
        if c not in known:
            known.add(c);s.add_clause(list(c))
block(vp)

# The polynomial interval encoding imposes both full ranks. The explicit
# embedding clauses above and below are redundant cuts for faster inference.
U={}
def rank(o,i,j,k):
    if k<=1:return T
    if k>13 or k>j-i+1:return -T
    return U[o,i,j,k]
for span in range(1,32):
    for i in range(32-span):
        j=i+span
        for o in (0,1):
            for k in range(2,min(14,span+1)+1):
                if k<=13:U[o,i,j,k]=new()
                z=rank(o,i,j,k)
                if o==0:a,b=rank(0,i+1,j,k),rank(1,i,j-1,k-1)
                else:a,b=rank(1,i,j-1,k),rank(0,i+1,j,k-1)
                join(z,a,-B[i,j],b)
                if k>2:add([-z,rank(o,i,j,k-1)])

# Extra globally valid cuts from single-letter changes. No restriction is
# placed on the unknown word by the choice of these separation examples.
for i in range(32):
    for t in range(11):
        if t!=seed[i]:
            v=seed[:i]+(t,)+seed[i+1:]
            block(violations(v,24))
print("SAT model:",len(profiles),"labeled profiles,",nv,"variables,",
      len(known),"explicit forbidden traversals",flush=True)
s.set_phases(ass)
last=-1
for d,g in enumerate(guards):
    begin=monotonic()
    status=None
    while status is None and monotonic()-start<246:
        s.conf_budget(6000)
        status=s.solve_limited(assumptions=[g])
    print("Maximum deletions",d,"represented canonical graphs",sum(z<=d for z in md),
          "status",status,"sec",round(monotonic()-begin,2),flush=True)
    if status is False:
        last=d
        continue
    if status is True:
        model=set(s.get_model())
        v=tuple(next(t for t,x in enumerate(row) if x in model) for row in X)
        w=tuple(v.count(t) for t in range(11))
        r=measure(v);checks,bad=local_checks(v)
        mask=sum(int(A[v[i],v[j]])<<k for k,(i,j) in enumerate(combinations(range(32),2)))
        tri=sum(int(A[v[i],v[j]]&A[v[j],v[k]]&A[v[i],v[k]])
                for i,j,k in combinations(range(32),3))
        assert w in profiles and 32-lcs(seed,v)<=d and bad==0
        assert max(r)<=13 and mask.bit_count()==194 and tri==0
        print("COUNTEREXAMPLE:",hex(mask),"ranks",r,"triangles",tri,"of 4960",
              "clique checks",checks,"word",v,"weights",w,flush=True)
    break
print("Largest exhausted edit radius",last,"(a neighborhood exclusion, not a whole-graph exclusion)")
s.delete()
```
