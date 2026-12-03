```python
import itertools as I
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Depth two: each of the three children is independently a seed OR any
# oriented one-level composition. Cover whole boxes of layouts with one
# simultaneous four-fragment colouring, including the fixed Petersen cap.
T=monotonic()
O=tuple(I.permutations(range(3)))
R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
def enc(k,c,d): return 12*k+4*c+d
def mx(W):
    groups={}
    for s in W: groups.setdefault(tuple(map(K,s)),[]).append(s)
    return tuple(sorted(s for b in groups.values() for s in b if not any(
        z!=s and all(dom(t,u) for t,u in zip(z,s)) for z in b)))
def cnf(g):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v:
                f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    return ds,f
def seedstates(g,p):
    ds,f=cnf(g)
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2)
    W=set()
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            W.add(tuple(enc(a[x],min([2]+[ds[x][v] for v in b if a[v]==2]),
                                 min([3]+[ds[x][v] for v in b if a[v]==3])) for x in p))
    return W,tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
h=nx.petersen_graph(); p=tuple(sorted(h[0])); h.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',h,p)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(i),g,p))

# On a moving outer interface use no D ports, at most one C, and D
# clearance at most 2. All interior joins of depth-one pieces use full data.
L=tuple(enc(k,c,d) for k in range(3) for c in ((0,) if k==2 else (1,2)) for d in (1,2))
U=[u for u in I.product(L,repeat=3) if sum(K(t)==2 for t in u)<=1]
ui={s:j for j,s in enumerate(U)}
sub={t:[u for u in L if dom(t,u)] for t in range(48)}
@lru_cache(None)
def down(s):
    if any(K(t)==3 for t in s) or sum(K(t)==2 for t in s)>1: return 0
    return sum(1<<ui[u] for u in I.product(*(sub[t] for t in s)))
@lru_cache(None)
def perm_down(z):
    s=(z//2304,z//48%48,z%48)
    return tuple(down(tuple(s[i] for i in o)) for o in O)
def pack(s): return (s[0]*48+s[1])*48+s[2]
pool={}
def keep(zs,desc):
    mm=[0]*6
    for z in zs:
        for i,b in enumerate(perm_down(z)): mm[i]|=b
    for b,o in zip(mm,O): pool.setdefault(b,(desc,o))

A=[]; G=[]; names=[]; cats=[]
for name,g,p in seeds:
    W,d=seedstates(g,p)
    if name=='P':
        cap=mx({s for s in W if all(K(t)!=3 for t in s)})
    W=mx(W)
    if name!='V': keep(map(pack,W),name)
    seen=set(); group=[]
    for o in O:
        w=tuple(sorted(tuple(s[i] for i in o) for s in W))
        gd=tuple(tuple(d[i][j] for j in o) for i in o)
        if (w,gd) not in seen:
            group.append(len(A)); seen.add((w,gd)); names.append((name,o)); G.append(gd)
            A.append(np.array(w,dtype=np.int32))
    cats.append(group)

@lru_cache(None)
def direct(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
def compose(ids):
    gg=[G[i] for i in ids]; mid=[g[0][1] for g in gg]; r,s,t=ids
    good=direct(r,s,mid[2])[:,:,None]&direct(s,t,mid[0])[None,:,:]&direct(t,r,mid[1]).T[:,None,:]
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            w=A[ids[i]]; sh=[1]*3; sh[i]=-1
            good &= ((K(w[:,0])!=3)|(K(w[:,1])!=3)).reshape(sh)
    ix=np.nonzero(good); w=[A[x][j] for x,j in zip(ids,ix)]; z=np.zeros(len(ix[0]),np.int32)
    for i in range(3):
        h=(i-1)%3; j=(i+1)%3
        a=w[i][:,2]; l=w[h][:,1]; r=w[j][:,0]
        dl=1+gg[i][2][0]; dr=1+gg[i][2][1]
        cc=np.minimum(C(a),np.minimum(dl+C(l),dr+C(r)))
        dd=np.minimum(D(a),np.minimum(dl+D(l),dr+D(r)))
        if dl==1 and mid[h]==0: dd=np.minimum(dd,2+D(w[j][:,1]))
        if dr==1 and mid[j]==0: dd=np.minimum(dd,2+D(w[h][:,0]))
        z=48*z+12*K(a)+4*cc+dd
    return np.unique(z).tolist()
for xyz in I.combinations_with_replacement(range(len(cats)),3):
    for ids in I.product(*(cats[i] for i in xyz)):
        keep(compose(ids),tuple(names[i] for i in ids))

minimal=[]
for m in sorted(pool,key=int.bit_count):
    if not any((t&m)==t for t in minimal): minimal.append(m)
assert all(minimal)
# The bare child is kept separate, with its true clearances and C allowed.
bare=len(minimal)
barewords=[(t,t,t) for t in (enc(0,2,3),enc(1,2,3),enc(2,0,3))]
freq=[sum((m>>i)&1 for m in minimal) for i in range(len(U))]
order=sorted((i for i in range(len(U)) if freq[i]),key=lambda i:-freq[i])
P=[U[i] for i in order]+barewords
def bits(b):
    while b:
        x=b&-b; yield x.bit_length()-1; b^=x
states=[sum(1<<j for j,i in enumerate(order) if (m>>i)&1) for m in minimal]
states.append(((1<<len(barewords))-1)<<len(order))
owner=[sum(1<<j for j,m in enumerate(states) if m>>i&1) for i in range(len(P))]
print("oriented restricted relations",len(pool),"minimal ignoring nonbare distances",bare,
      "number of witness words",len(P),"cap words",len(cap),"setup seconds",round(monotonic()-T,1),flush=True)

# For no D port, a new forbidden path through TWO joins must be C--bare--C.
# Every one-join conflict is tested by meet(). Three joins cannot conflict.
@lru_cache(None)
def neighbors(forward,throughbare):
    a,b=(1,0) if forward else (0,1)
    return [sum(1<<i for i,u in enumerate(P) if meet(t[a],u[b]) and not (
        throughbare and K(t[b])==K(u[a])==2)) for t in P]
def allowed(i,B,capword):
    j=(i+1)%3; h=(i-1)%3
    return sum(1<<v for v,s in enumerate(P) if meet(s[2],capword[i]) and
               not(B[j] and K(s[1])==K(capword[j])==2) and
               not(B[h] and K(s[0])==K(capword[h])==2))
def expand(desc):
    lookup={n:(g,p) for n,g,p in seeds}
    if isinstance(desc,str):
        g,p=lookup[desc]; m={v:i for i,v in enumerate(sorted(g))}
        return nx.relabel_nodes(g,m),tuple(m[x] for x in p)
    q=[]; g=nx.Graph()
    for part,o in desc:
        h,p=expand(part); n=len(g); g.add_nodes_from(n+x for x in h)
        g.add_edges_from((n+x,n+y) for x,y in h.edges); q.append(tuple(n+p[i] for i in o))
    g.add_edges_from((q[i][1],q[(i+1)%3][0]) for i in range(3))
    return g,tuple(t[2] for t in q)
def verify(ids):
    desc=tuple(('V',O[0]) if i==bare else pool[minimal[i]] for i in ids)
    g,p=expand(desc); h,q=expand('P'); n=len(g)
    g.add_edges_from((n+x,n+y) for x,y in h.edges)
    g.add_edges_from((p[i],n+q[i]) for i in range(3))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    ds,f=cnf(g)
    with Solver(name='m22',bootstrap_with=f) as s:
        sat=s.solve()
        if sat:
            m=set(s.get_model()); w=[next(c for c in range(4) if 4*v+c+1 in m) for v in range(len(g))]
            assert all(w[x]!=w[y] or ds[x][y]>R[w[x]] for x,y in I.combinations(g,2))
            return desc,len(g),''.join('ABCD'[c] for c in w)
    with Solver(name='g4',bootstrap_with=f) as s: assert not s.solve()
    return desc,len(g),('INDEPENDENT UNSAT',len(f),sorted(tuple(sorted(e)) for e in g.edges))

def cover(b):
    B=tuple(i<b for i in range(3))
    maps=[[bare] if v else list(range(bare)) for v in B]
    sz=list(map(len,maps)); full=(1<<sz[2])-1
    rem=[[full]*sz[1] for _ in range(sz[0])]
    own=[[sum(1<<j for j,v in enumerate(maps[h]) if owner[i]>>v&1) for i in range(len(P))] for h in range(3)]
    cw=[tuple(allowed(i,B,a) for i in range(3)) for a in cap]
    E01=neighbors(True,B[2]); E12=neighbors(True,B[0]); E02=neighbors(False,B[1])
    def find(ids):
        a,b,c=(states[j] for j in ids)
        for x,y,z in cw:
            aa=a&x; bb=b&y; cc=c&z
            if not (aa and bb and cc): continue
            for i in bits(aa):
                tail=cc&E02[i]
                if tail:
                    for j in bits(bb&E01[i]):
                        t=tail&E12[j]
                        if t: return i,j,(t&-t).bit_length()-1
        return None
    nbox=0; nmiss=0; examples=[]
    for i,row in enumerate(rem):
        for j in range(len(row)):
            while row[j]:
                k=(row[j]&-row[j]).bit_length()-1
                ids=(maps[0][i],maps[1][j],maps[2][k])
                w=find(ids)
                if w is None:
                    nmiss+=1
                    if len(examples)<2:
                        ex=verify(ids); examples.append(ex)
                        print("restricted miss, full-distance check",ex,flush=True)
                        if not isinstance(ex[-1],str): raise SystemExit
                    row[j]&=~(1<<k)
                    if nmiss>=100: return nbox,nmiss,False
                    continue
                x,y,z=(own[h][v] for h,v in enumerate(w))
                yz=list(bits(y)); nz=~z
                for a in bits(x):
                    rr=rem[a]
                    for t in yz: rr[t]&=nz
                nbox+=1
    return nbox,nmiss,True
for b in (3,2,1,0):
    print("bare children",b,"boxes, individual restricted misses, finished",cover(b),
          "elapsed",round(monotonic()-T,1),flush=True)
print("depth-two syntactic cap layouts (child seed or ordered one-level expression; all orders)",
      (9+9**3*6**3)**3*6**4)
```
