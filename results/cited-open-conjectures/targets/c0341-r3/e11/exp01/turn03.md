```python
from itertools import combinations, permutations, product
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from collections import Counter, deque
import networkx as nx

lib = """111251234643211 111252123543211 111253212443211 111254321143213 111254321165431 111341234532121 111343212143214 112151235632112 112152124532112 112153211232134 112153211254312 112153211265421 112241235532111 112243211154313 112263211354311 112621235132115 113141236532121 113142121232145 113143212165412 114641231532151 121262112454211 121331245421121 122142111243134 122162113443112 123131245421121 131362121454121""".split()
k=5; M=11; g=13
E=[(i,(i+1)%5) for i in range(5)]+[(j,i) for j in (5,6) for i in range(5)]
faces=[(j,i,(i+1)%5) for j in (5,6) for i in range(5)]
E4=list(combinations(range(4),2)); F4=list(combinations(range(4),3))
def typ(labels,f):
    return tuple(sorted(labels[frozenset(e)] for e in combinations(f,2)))
def good(t):
    a,b,c=t
    return c<=a+b and a+b+c<=g
tri=[t for t in product(range(1,7),repeat=3) if t==tuple(sorted(t)) and good(t)]
perm=[tuple(E4.index(tuple(sorted((p[i],p[j])))) for i,j in E4) for p in permutations(range(4))]
fidx=[[E4.index(e) for e in combinations(f,2)] for f in F4]
profiles=[]
for w in product(range(1,7),repeat=6):
    if any(w>tuple(w[j] for j in p) for p in perm):continue
    if all(good(sorted(w[j] for j in ids)) for ids in fidx):profiles.append(w)
print("eligible K4 orbits",len(profiles),"triangle types",len(tri),flush=True)

# Moment vector index 0 is the affine constant 1. Eliminate the single
# unfixed K4 moment (its four-way intersection) exactly.
keys=[None]+list(range(1,7))+tri
N=len(keys); ix={a:b for b,a in enumerate(keys)}
def moments4(w):
    lab=dict(zip(map(frozenset,E4),w))
    offsets=np.zeros((16,N),dtype=np.int16)
    for s in range(16):
        for t in range(15):
            if s&t!=s:continue
            u=tuple(i for i in range(4) if t>>i&1)
            sign=(-1)**(t.bit_count()-s.bit_count())
            if len(u)<=1: offsets[s,0]+=sign*(M if not u else k)
            elif len(u)==2: offsets[s,ix[lab[frozenset(u)]]]+=sign
            else: offsets[s,ix[typ(lab,u)]]+=sign
    return offsets
ev=[i for i in range(16) if i.bit_count()%2==0]
od=[i for i in range(16) if i.bit_count()%2]
ineq=set()
for w in profiles:
    off=moments4(w)
    ineq.update(a.tobytes() for a in (off[ev,None,:]+off[None,od,:]).reshape(-1,N))
D=np.stack([np.frombuffer(s,dtype=np.int16) for s in sorted(ineq)])
print("distinct exact K4 moment inequalities",len(D),flush=True)

# One law for every triangle shape, one pair intersection per edge label.
nv=N+128*len(lib)
ir=[];jc=[];va=[];rhs=[]
def row(entries,b):
    for c,v in entries:
        ir.append(len(rhs));jc.append(c);va.append(v)
    rhs.append(b)
for h,s in enumerate(lib):
    lab=dict(zip(map(frozenset,E),map(int,s)))
    for u,b,key in [((),M,None)]+[((i,),k,None) for i in range(7)]+[
            (e,0,lab[frozenset(e)]) for e in E]+[(f,0,typ(lab,f)) for f in faces]:
        mask=sum(1<<i for i in u)
        a=[(N+128*h+m,1) for m in range(128) if m&mask==mask]
        row(a+([] if key is None else [(ix[key],-1)]),b)
A=coo_matrix((va,(ir,jc)),shape=(len(rhs),nv)).tocsr()
ii,jj=np.nonzero(D)
B=coo_matrix((-D[ii,jj],(ii,jj)),shape=(len(D),nv)).tocsr()
bounds=[(1,1)]+[(max(0,k-q),min(k,k+1-q)) for q in range(1,7)]+[(0,k)]*len(tri)+[(0,None)]*(nv-N)
res=linprog(np.zeros(nv),A_ub=B,b_ub=np.zeros(len(D)),A_eq=A,b_eq=rhs,bounds=bounds,method="highs")
print("global LP:",res.message,flush=True)
if res.success:
    for cap in (120,5040,1000000,10**9):
        x=[F(float(z)).limit_denominator(cap) for z in res.x]
        if not all(z>=lo and (hi is None or z<=hi) for z,(lo,hi) in zip(x,bounds)):continue
        if not all(sum((x[c]*int(v) for c,v in zip(A.indices[a:b],A.data[a:b]) if x[c]),F())==y
                   for a,b,y in zip(A.indptr,A.indptr[1:],rhs)):continue
        if not all(sum(int(d)*x[i] for i,d in enumerate(r) if d)>=0 for r in D):continue
        L=lcm(*(z.denominator for z in x))
        print("EXACT joint certificate; bipyramid/K4 palette",M*L,k*L,
              "block mass denominator",L,"global moment denominator",lcm(*(z.denominator for z in x[:N])))
        print("pairs",*[str(z) for z in x[1:7]])
        print("triple intersections:",' '.join(''.join(map(str,t))+':'+str(x[ix[t]]) for t in tri))
        break
    else: print("no exact reconstruction at attempted caps")

# Independently expand the first eligible K4 with four *different* attachable
# face types. Match face labels, keep precisely one pair of paths per edge.
lookup={}
for s in lib:
    lab=dict(zip(map(frozenset,E),map(int,s)))
    for f in faces:
        for u in permutations(f):
            sig=tuple(lab[frozenset(e)] for e in combinations(u,2))
            lookup.setdefault(sig,(s,u))
for w in profiles:
    lab=dict(zip(map(frozenset,E4),w))
    sigs=[tuple(lab[frozenset(e)] for e in combinations(f,2)) for f in F4]
    if not all(a in lookup for a in sigs) or len({tuple(sorted(a)) for a in sigs})!=4:continue
    nxt=4;maps=[]
    for f,sig in zip(F4,sigs):
        s,u=lookup[sig];maps.append((s,u,f));p=dict(zip(u,f))
        for v in range(7):
            if v not in p:p[v]=nxt;nxt+=1
        for e,q in zip(E,map(int,s)):
            ab=frozenset(p[v] for v in e)
            assert ab not in lab or lab[ab]==q
            lab[ab]=q
    G=nx.Graph()
    for (a,b),q in lab.items():
        for d in (2*q,g-2*q):
            path=[a]+list(range(nxt,nxt+d-1))+[b]
            nxt+=d-1;nx.add_path(G,path)
    def odd_bfs(G):
        best=len(G)+1
        for v in G:
            start=2*v;dist={start:0};Q=deque([start])
            while Q:
                i=Q.popleft();d=dist[i]+1
                if d>=best:continue
                for u in G[i//2]:
                    j=2*u+1-(i%2)
                    if j==start+1:best=d;break
                    if j not in dist:dist[j]=d;Q.append(j)
        return best
    print("sample K4",w,"maps",maps,"expanded (V,E,planar,odd girth)",
          (len(G),G.number_of_edges(),nx.check_planarity(G)[0],odd_bfs(G)))
    break
```
