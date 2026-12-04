```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np

# Resolve the six-hub disks with a triangular interior-core face by
# projecting the interior exactly onto its three attachment vertices.
# If an equivalent planar replacement uses <=2 additional hubs, the
# already finished five-hub extension result applies to EVERY collar.
start = monotonic()
deadline = start + 275
def edge(i,j): return (min(i,j),max(i,j))
ports = (0,1,2)
inner = (3,4,5)
pairs = list(combinations(range(6),2))
def relabel(E,p):
    return tuple(sorted(edge(p[a],p[b]) for a,b in E))

cores = set()
for g in nx.graph_atlas_g():
    if len(g)!=6 or g.number_of_edges()!=12: continue
    ok,emb=nx.check_planarity(g)
    if not ok: continue
    seen=set()
    for a,b in emb.edges():
        if (a,b) in seen: continue
        face=emb.traverse_face(a,b,seen)
        assert len(face)==3
        cores.add(min(relabel(g.edges,dict(zip(f+t,range(6))))
                      for f in permutations(face)
                      for t in permutations(set(g)-set(face))))
print("Rooted triangulated cores:",len(cores),flush=True)

P=[sum(1<<j for j in c) for c in combinations(range(5),2)]
def pal(m,p): return sum(1<<p[j] for j in range(5) if m>>j&1)
palette=[{a:pal(a,p) for a in P} for p in permutations(range(5))]
reps=[]; done=set()
for t in product(P,repeat=3):
    if t not in done:
        reps.append(t); done.update(tuple(g[a] for a in t) for g in palette)
print("Labeled-port triples modulo palette permutations:",len(reps),flush=True)

# For each hub count, bit j encodes a complete Petersen assignment.
# Reserve a carry bit after every port-triple block, so nonemptiness of
# all conditional assignment sets can be extracted in one addition.
tables={}
for k in range(4):
    es=list(combinations(range(3+k),2))
    N=10**k; nb=(len(reps)*(N+1)+7)//8
    buf={(e,l):bytearray(nb) for e in es for l in (1,2,3)}
    for j,r in enumerate(reps):
        for i,t in enumerate(product(P,repeat=k)):
            w=r+t; bit=j*(N+1)+i; q,rem=divmod(bit,8)
            for e in es:
                x,y=w[e[0]],w[e[1]]
                buf[e,1 if not x&y else 2][q] |= 1<<rem
                if x!=y: buf[e,3][q] |= 1<<rem
    low=sum(((1<<N)-1)<<(j*(N+1)) for j in range(len(reps)))
    mark=sum(1<<(N+j*(N+1)) for j in range(len(reps)))
    tab=[(low,)+(tuple(int.from_bytes(buf[e,l],'little') for l in (1,2,3))) for e in es]
    tables[k]=(N,low,mark,tab)

@lru_cache(maxsize=16000)
def unpack(k,m):
    N=tables[k][0]
    return sum(((m>>(N+j*(N+1)))&1)<<j for j in range(len(reps)))

def trace(k,ls):
    N,x,mark,tab=tables[k]
    for a,t in zip(ls,tab):
        if a: x &= t[a]
    return unpack(k,(x+tables[k][1])&mark)

@lru_cache(maxsize=80000)
def small(k,ls):
    return trace(k,ls)

def positions(vs):
    return [pairs.index(edge(a,b)) for a,b in combinations(vs,2)]
idx0=positions(ports)
idx1=[positions(ports+(a,)) for a in inner]
idx2=[positions(ports+t) for t in combinations(inner,2)]
five=list(combinations(range(5),2))
omit=[five.index((a,b)) for a in ports for b in (3,4)]

def experiment(H,limit):
    eix={e:i for i,e in enumerate(H)}
    # All optional or length >=4 edges can first be omitted for extension.
    # An omitted edge can then be added with length 2 if its endpoints
    # already have a 2-walk, and length 3 otherwise, preserving odd girth.
    rows=np.indices((3,)*len(H),dtype=np.int8).reshape(len(H),-1).T+1
    eligible=np.ones(len(rows),dtype=bool)
    for t in (3,4,5):
        for vs in combinations(range(6),t):
            for tail in permutations(vs[1:]):
                if tail[0]>tail[-1]: continue
                w=vs[:1]+tail
                es=[edge(w[i-1],w[i]) for i in range(t)]
                if all(e in eix for e in es):
                    d=sum(rows[:,eix[e]] for e in es)
                    eligible &= (d>=7)|(d%2==0)
    rows=rows[eligible]
    eligible=len(rows)
    keep=np.ones(len(rows),dtype=bool)
    for f in permutations(ports):
        for t in permutations(inner):
            p=f+t
            if relabel(H,p)!=H: continue
            inds=[eix[edge(p[a],p[b])] for a,b in H]
            eq=np.ones(len(rows),dtype=bool); gt=np.zeros(len(rows),dtype=bool)
            for i,j in enumerate(inds):
                if i!=j:
                    gt |= eq & (rows[:,i]>rows[:,j])
                    eq &= rows[:,i]==rows[:,j]
            keep &= ~gt
    rows=rows[keep]
    counts=Counter(); hard=[]
    for base in range(0,len(rows),512):
        if monotonic()>limit: break
        r=rows[base:base+512]; n=len(r)
        direct=np.zeros((n,len(pairs)),np.int8)
        direct[:,[pairs.index(e) for e in H]]=r
        # The strongest private path constraint implied by an actual walk
        # of length <=3. Such shortcut paths map back to the original core,
        # so using them cannot introduce a short odd walk, even at the seam.
        U={e:direct[:,i]==1 for i,e in enumerate(pairs)}
        D={e:(direct[:,i]==2).copy() for i,e in enumerate(pairs)}
        for e in pairs:
            a,b=e
            for z in range(6):
                if z not in e: D[e] |= U[edge(a,z)]&U[edge(b,z)]
        M=np.zeros_like(direct)
        for i,e in enumerate(pairs):
            a,b=e; O=(direct[:,i]==3)|U[e]
            for z in range(6):
                if z not in e:
                    f,g=edge(a,z),edge(b,z)
                    O |= (U[f]&D[g])|(D[f]&U[g])
            assert not np.any(O&D[e])
            M[:,i]=np.where(U[e],1,np.where(D[e],2,np.where(O,3,0)))
        for orig,metric in zip(direct.tolist(),M.tolist()):
            target=trace(3,orig)
            if small(0,tuple(metric[i] for i in idx0))==target:
                counts[0]+=1; continue
            if any(small(1,tuple(metric[i] for i in ix))==target for ix in idx1):
                counts[1]+=1; continue
            found=False
            for ix in idx2:
                ls=[metric[i] for i in ix]
                # K5 minus an inner-to-port edge has a drawing inside
                # triangle 012. Every subgraph inherits that drawing.
                for j in omit:
                    v=ls[j]; ls[j]=0
                    if small(2,tuple(ls))==target: found=True
                    ls[j]=v
                    if found: break
                if found: break
            if found:
                counts[2]+=1
            else:
                counts["unreduced"]+=1
                if len(hard)<3: hard.append((tuple(orig[pairs.index(e)] for e in H),target))
    return eligible,len(rows),dict(counts),hard

for H in sorted(cores,key=lambda H:(len(set(dict(nx.Graph(H).degree()).values())),H)):
    if monotonic()>=deadline: break
    t=monotonic()
    res=experiment(H,min(deadline,t+70))
    print("Core",H,"eligible / symmetry classes / reductions by retained inner hubs / hard examples:",
          res,"seconds",round(monotonic()-t,1),flush=True)
```
