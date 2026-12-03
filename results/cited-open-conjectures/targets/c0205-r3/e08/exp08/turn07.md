```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np

V = range(18)
F, A = (1 << 18)-1, 511
B = F ^ A

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def match(rs, target):
    mates = {}
    def aug(i, seen):
        for j in bits(rs[i]):
            if j in seen:
                continue
            seen.add(j)
            if j not in mates or aug(mates[j], seen):
                mates[j] = i
                return True
        return False
    return any(aug(i, set()) and len(mates) == target for i in range(len(rs)))

S = [sum(1 << v for v in s) for k in range(4) for s in combinations(V,k)]
assert len(S) == 988
alive = [sum(1 << j for j,s in enumerate(S) if not s >> v & 1) for v in V]

def closure(C):
    R = [[alive[u] & alive[v] if u == v or C[u] >> v & 1 else 0
          for v in V] for u in V]
    for k in V:
        K = R[k]
        for u in V:
            p = R[u][k]
            if p and u != k:
                R[u] = [a | (p & b) for a,b in zip(R[u],K)]
    failed = 0
    eligible = [0]*18
    for u in V:
        for v in V:
            d = alive[u] & alive[v] & ~R[u][v]
            if d:
                failed |= d
                eligible[u] |= 1 << v
    return R, failed, eligible

# Independent swap audit: derive cut clauses directly from transitive closure
# in each of the 988 deletions, without assuming the forest property.
G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
edge = sorted(tuple(sorted(e)) for e in G.edges())
rows = tuple(sum(1<<j for j in V if i!=j and set(edge[i])&set(edge[j])) for i in V)
ix = {e:i for i,e in enumerate(edge)}
autos = [tuple(ix[tuple(sorted((p[u],p[v])))] for u,v in edge)
         for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
swaps = [s for s in combinations(V,2) if not rows[s[0]] >> s[1] & 1]
def permcol(x,ss):
    for a,b in ss:
        z = ((x>>a)^(x>>b))&1
        x = x^(z<<a)^(z<<b)
    return x

U = np.arange(F+1,dtype=np.int32)
pc = np.array([i.bit_count() for i in range(F+1)],dtype=np.int16)
un,once = np.zeros_like(U),np.zeros_like(U)
for u,r in enumerate(rows):
    a=1<<u
    un[a:2*a]=un[:a]|r
    once[a:2*a]=(once[:a]&~r)|(r&~un[:a])
T0=U[pc==9]
tf=[((T0>>i)&1).astype(np.int16) for i in V]
nt=[pc[T0&r] for r in rows]
q0=sum(x*(1-t) for x,t in zip(nt,tf))
sel=(pc>=2)&(pc<=13)&(pc[un&~U]<=6)
us,bs,os=U[sel],un[sel],once[sel]

P=np.array(list(permutations(range(9))),dtype=np.uint8)
N=len(P)
ALL=(1<<N)-1
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
cell=[[pack(P[:,i]==j) for j in range(9)] for i in range(9)]
@lru_cache(maxsize=1024)
def rowhit(i,r):
    z=0
    for j in bits(r):
        z |= cell[i][j]
    return z
@lru_cache(maxsize=1024)
def avoid(l,r):
    if not l or not r:
        return ALL
    if l.bit_count()+r.bit_count()>9:
        return 0
    i=(l&-l).bit_length()-1
    return avoid(l^(1<<i),r)&~rowhit(i,r)
def proj(m,vs):
    return sum(1<<i for i,v in enumerate(vs) if m>>v&1)

todo={(s,t) for s,t in combinations(swaps,2) if len(set(s+t))==4}
sw=Counter()
example=None
while todo:
    ss=min(todo)
    orb={tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in ss)) for p in autos}
    todo-=orb
    w=len(orb)
    q=q0.copy()
    for a,b in ss:
        q+=(nt[a]-nt[b])*(tf[a]-tf[b])
    ts=T0[q<=8]
    if not len(ts): continue
    C=tuple(permcol(r,ss) for r in rows)
    bds=permcol(bs,ss)&~us
    sel2=pc[bds]<=4
    left,bd=us[sel2],bds[sel2]
    unique=permcol(os[sel2],ss)&bd
    plaus=[0]*18
    for v in V:
        m=int(np.bitwise_or.reduce(left[((unique>>v)&1)!=0],initial=0))
        for u in bits(m):
            if C[u]>>v&1: plaus[u] |= 1<<v
    for u in V:
        bad=C[u]&~plaus[u]
        if bad:
            ts=ts[((ts>>u&1)==0)|((ts&bad)==bad)]
    ts=[int(T) for T in ts if match([C[v]&int(T) for v in bits(F^int(T))],4)]
    if not ts: continue
    R,failed,E=closure(C)
    cuts=set()
    for j in bits(failed):
        live=F^S[j]
        b=1<<j
        reach={sum(1<<v for v in V if R[u][v]&b) for u in bits(live)}
        closed={0}
        for z in reach:
            closed |= {a|z for a in closed}
        cuts.update((a,live^a) for a in closed if a and a!=live)
    for T in ts:
        H=F^T
        aa,bb=list(bits(T)),list(bits(H))
        er=[proj(E[u],bb) for u in aa]
        pm=ALL
        for i,r in enumerate(er):
            pm &= rowhit(i,r)
        if not pm: continue
        sw["orientations"]+=w
        sw["eligible_PM"]+=w*pm.bit_count()
        strong=pm
        hull_ok=True
        for u,z in sorted(cuts):
            l,r=proj(u,aa),proj(z,bb)
            if not any(er[i]&r for i in bits(l)):
                hull_ok=False
                strong=0
                if example is None:
                    example=(ss,T,list(bits(F^(u|z))),list(bits(u)),list(bits(z)))
                break
            strong &= ~avoid(l,r)
        sw["eligible_hull_strong_orientations"]+=w*int(hull_ok)
        sw["strong_PM_before_forest"]+=w*strong.bit_count()
        if strong:
            ids=np.flatnonzero(np.unpackbits(
                np.frombuffer(strong.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                bitorder="little")[:N])
            labels=np.tile(np.arange(9,dtype=np.uint8),(len(ids),1))
            ix0=np.arange(len(ids))
            ok=np.ones(len(ids),dtype=bool)
            for i,x in enumerate(aa):
                for j,y in enumerate(bb):
                    if not C[x]>>y&1: continue
                    a=labels[ix0,P[ids,i]]
                    b=labels[:,j].copy()
                    ok &= a!=b
                    labels=np.where(labels==a[:,None],b[:,None],labels)
            sw["strong_forest_PM"]+=w*int(ok.sum())
assert sw["orientations"]==408 and sw["eligible_PM"]==26147520
print("Swap independent 988-layer audit",dict(sw),"first failed hull (swaps,T,S,U,W)",example,flush=True)

# Prism: find a numerical cut obstruction that applies to all bijections at once.
edge=[]
for i in range(6):
    j=(i+1)%6
    edge.extend([{i,j},{6+i,6+j},{i,6+i}])
rows=tuple(sum(1<<j for j in V if i!=j and edge[i]&edge[j]) for i in V)
AB=[(u,v) for u in bits(A) for v in bits(rows[u]&B)]
BA=[(v,u) for u,v in AB]
bases=set()
for rem in combinations(AB,4):
    keep=set(AB)-set(rem)
    if len({u for u,v in keep})!=4 or len({v for u,v in keep})!=4: continue
    for rev in permutations(BA,4):
        C=list(rows)
        for (a,b),(c,d) in zip(rem,rev):
            if a==d or c==b or C[a]>>d&1 or C[c]>>b&1: break
            C[a]^=(1<<b)|(1<<d)
            C[c]^=(1<<d)|(1<<b)
        else:
            bases.add(tuple(C))
assert len(bases)==1237

def unions(rs):
    z=np.zeros(1<<len(rs),dtype=np.int32)
    for i,r in enumerate(rs):
        b=1<<i
        z[b:2*b]=z[:b]|r
    return z
def boundary(rs,u):
    return (unions(rs[:9])[u&A]|unions(rs[9:])[u>>9])&~u

fixed=tuple(r&(A if u<9 else B) for u,r in enumerate(rows))
U=U[(pc>=2)&(pc<=13)&(pc[boundary(fixed,U)]<=4)]
dist=Counter()
for C in bases:
    bd=boundary(C,U)
    ok=pc[bd]<=4
    u,b=U[ok],bd[ok]
    freeA=pc[A&~(u|b)]
    l=pc[u&B]
    zero=pc[b]<=3
    L,R=u[zero],F^(b[zero]|u[zero])
    E=[int(np.bitwise_or.reduce(R[((L>>x)&1)!=0],initial=0))&A for x in range(9,18)]
    pm=match(E,9)
    # With U fixed, pad the mandatory separator to size three by preferentially
    # removing heads in A. Any bijection has >= max(0, |U∩B|+|W∩A|-9) crossings.
    zmin=int(np.maximum(0,(l+np.maximum(0,freeA-(3-pc[b]))-9)[zero]).min(initial=10))
    omin=10
    for x in range(9,18):
        for y in bits(C[x]&A):
            incoming=sum(1<<v for v in V if C[v]>>y&1)
            one=((b>>y)&1!=0)&((u&incoming)==(1<<x))
            # The mandatory separator is b-{y}; y must remain in W.
            om=np.maximum(0,l+1+np.maximum(0,freeA-(4-pc[b]))-9)
            omin=min(omin,int(om[one].min(initial=10)))
    dist[pm,zmin,omin]+=1
print("Prism (eligible perfect matching?, minimum forced added crossings on zero-cut,"
      " minimum on old-heavy sole-crossing cut):base count; 10 denotes no such cut",
      sorted(dist.items()),flush=True)

# Validate an explicit prism completion directly from the definitions.
C=(46,65588,32835,353,418,27,777,1300,216,88064,26752,1728,180736,214016,13824,137220,174080,110592)
assert C in bases
M=tuple(zip(range(9,18),(0,1,2,3,4,5,8,6,7)))
D=list(C)
for u,v in M:
    assert not D[u]>>v&1
    D[u]|=1<<v
assert not closure(D)[1]
degree=Counter((r.bit_count(),sum(z>>i&1 for z in D)) for i,r in enumerate(D))
removable=[]
crit=0
for u in V:
    for v in bits(D[u]):
        H=D.copy()
        H[u]^=1<<v
        if closure(H)[1]:
            crit+=1
        else:
            removable.append((u,v))
print("Explicit prism: 988/988 strong; (out,in):count",dict(degree),
      "critical arcs",crit,"removable",removable)
for e in (M[0],next(e for e in removable if e not in M)):
    G=nx.DiGraph()
    G.add_edges_from((u,v) for u in V for v in bits(D[u]) if (u,v)!=e)
    paths=list(nx.node_disjoint_paths(G,*e))
    assert len(paths)>=4
    print("bypasses",e,paths)
```
