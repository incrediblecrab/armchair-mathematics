```python
import itertools as it
import math
from collections import Counter, deque
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog

target = 0x555617196d
def edge(u,v):
    return (u,v) if u<v else (v,u)

def bases():
    yield "nx",nx.icosahedral_graph()
    for poles in [(0,11),(0,1),(10,11)]:
        a,b=poles
        rest=sorted(set(range(12))-{a,b})
        for interleave in (False,True):
            x,y=(rest[::2],rest[1::2]) if interleave else (rest[:5],rest[5:])
            for rev in (False,True):
                for off in (0,-1):
                    z=y[::-1] if rev else y
                    g=nx.Graph()
                    for i in range(5):
                        g.add_edges_from([(a,x[i]),(b,z[i]),(x[i],x[(i+1)%5]),(z[i],z[(i+1)%5]),(x[i],z[(i+off)%5]),(x[i],z[(i+off+1)%5])])
                    yield str((poles,interleave,rev,off)),g
    f=(1+math.sqrt(5))/2
    for start in [(0,1,f),(0,f,1)]:
        pts=[tuple(s[(i+j)%3]*(p if j==0 else q if j==1 else 1) for j in range(3))
             for s in [] for i in [] for p,q in []]
        pts=[]
        for i in range(3):
            for p,q in it.product([-1,1],repeat=2):
                v=[0,p*start[1],q*start[2]]
                pts.append(tuple(v[i:]+v[:i]))
        for h,seq in enumerate((pts,sorted(pts),list(reversed(pts)))):
            g=nx.Graph()
            g.add_nodes_from(range(12))
            g.add_edges_from((i,j) for i,j in it.combinations(range(12),2) if abs(math.dist(seq[i],seq[j])-2)<1e-8)
            yield "coord"+str((start[1],h)),g

def oddg(es,n=42):
    adj=[[] for _ in range(n)]
    for u,v in es:
        adj[u].append(v);adj[v].append(u)
    best=n+1
    for s in range(n):
        d=[-1]*n;d[s]=0;q=deque([s])
        while q:
            u=q.popleft()
            if 2*d[u]+1>=best: continue
            for v in adj[u]:
                if d[v]<0:
                    d[v]=d[u]+1;q.append(v)
                elif d[v]==d[u]:
                    best=min(best,2*d[u]+1)
                    if best<=7:return best
    return best

def analyze(es,desc):
    g=nx.Graph();g.add_nodes_from(range(42));g.add_edges_from(es)
    sets=list(nx.find_cliques(nx.complement(g)))
    B=np.zeros((len(sets),42),dtype=np.int8)
    for i,I in enumerate(sets):B[i,I]=1
    lp=linprog(-np.ones(42),A_ub=B,b_ub=np.ones(len(B)),bounds=(0,None),method="highs")
    assert lp.success
    ratio=Fraction(-lp.fun).limit_denominator(10000)
    if ratio!=Fraction(66,29):return str(ratio)
    w=np.rint(29*lp.x).astype(int)
    if w.sum()!=66 or min(w)<0 or max(B@w)!=29:
        from scipy.optimize import milp,LinearConstraint,Bounds
        from scipy.sparse import csr_matrix
        res=milp(np.zeros(42),integrality=np.ones(42),bounds=Bounds(0,29),
                 constraints=[LinearConstraint(csr_matrix(B),-np.inf,29),LinearConstraint(np.ones((1,42)),66,66)])
        if not res.success: return "66/29, no integral weighting recovered"
        w=np.rint(res.x).astype(int)
    assert w.sum()==66 and max(B@w)==29 and min(w)>=0
    print("MATCH",desc,"maximal independent sets",len(B),flush=True)
    print("E =",sorted(es),flush=True)
    print("w =",w.tolist(),flush=True)
    raise SystemExit

seenbase=set(); stats=Counter(); values=Counter()
for name,H in bases():
    basekey=tuple(sorted(edge(*e) for e in H.edges()))
    if basekey in seenbase:continue
    seenbase.add(basekey)
    faces=[t for t in it.combinations(range(12),3) if all(H.has_edge(*e) for e in it.combinations(t,2))]
    assert len(faces)==20
    rotations=[]
    for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        if all(p[p[p[i]]]==i and p[i]!=i for i in H) and tuple(p[i] for i in range(12))<tuple(p[p[i]] for i in range(12)):
            rotations.append(p)
    assert len(rotations)==10
    ed0=[edge(*e) for e in H.edges()]
    edf=list(dict.fromkeys(e for t in faces for e in it.combinations(t,2)))
    for oldorder in dict.fromkeys(map(tuple,(basekey,ed0,edf,sorted(basekey,key=lambda e:e[::-1])))):
        mid={e:i+12 for i,e in enumerate(oldorder)}
        spokes=[edge(v,mid[e]) for e in oldorder for v in e]
        rims=[]; faceorder=[]
        for a,b,c in faces:
            x,y,z=mid[a,b],mid[b,c],mid[a,c]
            rims.extend([edge(x,y),edge(y,z),edge(z,x)])
            faceorder.extend([edge(a,x),edge(x,b),edge(b,y),edge(y,c),edge(c,z),edge(z,a),edge(x,y),edge(y,z),edge(z,x)])
        allE=sorted(spokes+rims)
        idx={e:i for i,e in enumerate(allE)}
        tri=[sum(1<<idx[edge(u,v)] for u,v in it.combinations(t,2)) for t in (
            (a,b,c) for a,b in allE for c in range(b+1,42) if (a,c) in idx and (b,c) in idx)]
        assert len(tri)==80
        orders=[]
        for seq in [allE,spokes+rims,rims+spokes,faceorder,sorted(allE,key=lambda e:e[::-1]),sorted(rims)+sorted(spokes)]:
            seq=list(dict.fromkeys(seq))
            graph=nx.Graph();graph.add_edges_from(seq)
            seq2=[edge(*e) for e in graph.edges()]
            for s in [seq,seq2,seq[::-1],seq2[::-1]]:
                ids=tuple(idx[e] for e in s)
                if ids not in orders:orders.append(ids)
        seen=set()
        for p in rotations:
            r=list(range(42))
            for u in range(12):r[u]=p[u]
            for (u,v),m in mid.items():r[m]=mid[edge(r[u],r[v])]
            oid={}
            for i,(u,v) in enumerate(allE):
                if i not in oid:
                    o=tuple(sorted([i,idx[edge(r[u],r[v])],idx[edge(r[r[u]],r[r[v]])]]))
                    for j in o:oid[j]=o
            for h,order in enumerate(orders):
                orbs=list(dict.fromkeys(oid[i] for i in order))
                for complement in [False,True]:
                    mask=target^(((1<<40)-1) if complement else 0)
                    em=sum(1<<j for i,o in enumerate(orbs) if mask>>i&1 for j in o)
                    if em in seen:continue
                    seen.add(em);stats["decoded"]+=1
                    if any(em&t==t for t in tri):continue
                    es=[e for j,e in enumerate(allE) if em>>j&1]
                    if oddg(es)!=9:continue
                    stats["oddg9"]+=1
                    if any(oddg(es+[allE[j] for j in o])>=9 for i,o in enumerate(orbs) if not (mask>>i&1)):continue
                    stats["maximal"]+=1
                    values[analyze(es,(name,oldorder,h,complement))]+=1
print("Numbering trials:",dict(stats),"maximal graph LP screens:",dict(values),flush=True)
```
