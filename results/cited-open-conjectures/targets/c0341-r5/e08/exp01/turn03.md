```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
D = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in D.edges())
idx = {e:i for i,e in enumerate(E)}
F = [s for s in it.combinations(range(12),3)
     if all(e in idx for e in it.combinations(s,2))]
B = [tuple(i for i,f in enumerate(F) if u in f and v in f) for u,v in E]
ends = np.array(B)
inc = [sum(1<<j for j,e in enumerate(E) if u in e) for u in range(12)]
A = [tuple(idx[tuple(sorted((a[u],a[v])))] for u,v in E)
     for a in nx.isomorphism.GraphMatcher(D,D).isomorphisms_iter()]
def image(a,z):
    return sum(1<<a[j] for j in range(30) if z>>j&1)

# First certify every positive integral expansion, independent of parity.
# A short expanded cycle must project to a simple core cycle.
H = nx.Graph(B)
short = set()
def walk(path):
    u = path[-1]
    for v in H[u]:
        if v==path[0] and len(path)>=3 and path[1]<u:
            short.add(tuple(path))
        elif v>path[0] and v not in path and len(path)<7:
            walk(path+[v])
for u in H: walk([u])
faces = {frozenset(i for i,f in enumerate(F) if u in f) for u in D}
assert {frozenset(c) for c in short} == faces and len(short)==12
# n=20+54-30=44. Every cyclic 2-connected subgraph has girth >=8,
# so m/v <= (4/3)(1-2/44)=14/11 < 9/7; bridges do not hurt.
print("positive support: short core cycles",Counter(map(len,short)),
      "all facial; n=44, mad<=28/11, Thm 1 gives chi_f<=198/85",flush=True)

# Test dense parity cells INCLUDING zero lengths. Enumerate all integral
# degree solutions, discard precisely those violating an odd-cut inequality,
# and cover the rest with exactly checked branch colorings.
allmask=(1<<30)-1
def dense_reps(h):
    left=set()
    for c in it.combinations(range(30),h):
        z=sum(1<<j for j in c)
        if all((t&z).bit_count()%2==0 for t in inc):
            left.add(z)
    out=[]
    while left:
        z=min(left)
        orb={image(a,z) for a in A}
        left-=orb
        out.append((z,len(orb)))
    return out

sat=Solver(name="g4")
Y=[[1+7*u+c for c in range(7)] for u in range(20)]
for row in Y:
    for s in it.combinations(row,4): sat.add_clause([-x for x in s])
    for s in it.combinations(row,5): sat.add_clause(list(s))
for c,x in enumerate(Y[0]): sat.add_clause([x if c<3 else -x])
G=[[351+6*j+l for l in range(6)] for j in range(30)]
for j,(u,v) in enumerate(B):
    both=[141+7*j+c for c in range(7)]
    for h,a,b in zip(both,Y[u],Y[v]):
        sat.add_clause([-h,a]);sat.add_clause([-h,b]);sat.add_clause([h,-a,-b])
    for l,g in enumerate(G[j]):
        if l%2:
            for s in it.combinations(both,1+l//2):
                sat.add_clause([-g]+[-x for x in s])
        elif l==0:
            for a,b in zip(Y[u],Y[v]):
                sat.add_clause([-g,-a,b]);sat.add_clause([-g,a,-b])
        else:
            for s in it.combinations(both,7-(3-l//2)+1):
                sat.add_clause([-g]+list(s))
def certificate(row,P):
    if not sat.solve(assumptions=[G[j][int(l)] for j,l in enumerate(row) if l<6]):
        return None
    pos=set(x for x in sat.get_model() if x>0)
    colors=[sum(1<<i for i,x in enumerate(r) if x in pos) for r in Y]
    assert all(c.bit_count()==3 for c in colors)
    cs=np.array([(colors[u]&colors[v]).bit_count() for u,v in B],np.uint8)
    cost=np.where(P!=0,1+2*cs,2*(3-cs))
    assert np.all(cost<=row)
    return cost

shores=[]
for k in (3,5):
    for S in it.combinations(range(12),k):
        mask=0
        for u in S: mask^=inc[u]
        shores.append(mask)

# Fixed elimination order with a small live frontier.
todo=set(range(12)); order=[]
while todo:
    u=min(todo,key=lambda v:(sum(w in todo for w in D[v]),v))
    order.append(u);todo.remove(u)
later=[[(v,idx[tuple(sorted((u,v)))]) for v in D[u]
        if order.index(v)>i] for i,u in enumerate(order)]
def vectors(P):
    r=[(9-sum(int(P[j]) for j in range(30) if m>>j&1))//2 for m in inc]
    L=bytearray(P.tobytes())
    buf=bytearray()
    def vertex(i):
        if i==12:
            buf.extend(L)
            return
        u=order[i]
        a=later[i]
        def assign(t,n):
            if not n:
                vertex(i+1);return
            if t==len(a):return
            v,j=a[t]
            lo=max(0,n-sum(r[w] for w,h in a[t+1:]))
            for d in range(lo,min(n,r[v])+1):
                r[v]-=d;L[j]+=2*d
                assign(t+1,n-d)
                r[v]+=d;L[j]-=2*d
        assign(0,r[u])
    vertex(0)
    return np.frombuffer(buf,np.uint8).reshape(-1,30)

for h in (4,6):
    reps=dense_reps(h)
    print("even-edge count",h,"parity orbits",len(reps),flush=True)
    total=Counter()
    for z,orb in reps:
        if time.monotonic()-start>215:
            print("time guard before parity zero mask",z,flush=True)
            break
        p=allmask^z
        P=np.array([p>>j&1 for j in range(30)],np.uint8)
        V=vectors(P)
        raw=len(V)
        ok=np.ones(raw,dtype=bool)
        for t in shores:
            if (t&p).bit_count()<9:
                jj=[j for j in range(30) if t>>j&1]
                ok &= V[:,jj].sum(axis=1)>=9
        V=V[ok]
        n=len(V)
        # One or zero contracted edges still cannot shorten a nonfacial
        # cycle of length >=8 to an EVEN length below 8. Odd girth is >=9.
        easy=(V==0).sum(axis=1)<=1
        numeasy=int(easy.sum())
        V=V[~easy]
        bank=failed=0
        first=None
        while len(V):
            cost=certificate(V[0],P)
            if cost is None:
                if first is None: first=V[0].tolist()
                failed+=1
                V=V[1:]
            else:
                bank+=1
                V=V[~np.all(V>=cost,axis=1)]
        print("z,orbit,degree-solutions,admissible,density-certified,"
              "coloring-bank,uncertified:",z,orb,raw,n,numeasy,bank,failed,
              "first failure",first,"sec",round(time.monotonic()-start,1),flush=True)
        total.update(raw=raw,admissible=n,labeled=n*orb,
                     labeled_pass=(n-failed)*orb)
    print("subtotal",h,dict(total),flush=True)
```
