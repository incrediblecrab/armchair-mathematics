```python
import base64, itertools as it, time, zlib
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Eliminate each of the five matching-edge states before blocking a layout.
# This blocks a product of five binary relations, not just ten unary sets.
start=time.monotonic()
rec=[(a,b,d) for a,b,d in it.product(range(4),range(4),range(2))
     if a!=b and (3 not in (a,b) or d)]
ri={r:i for i,r in enumerate(rec)}
def ok(i,j):
    a,b,d=rec[i];u,v,e=rec[j]
    return (u,v)==(b,a) and d+e-(a==3)-(b==3)<=1
joins=[(i,j) for i in range(18) for j in range(18) if ok(i,j)]
assert len(joins)==24
def profile(F,pp):
    G=F.copy();ghost=[('g',i) for i in range(3)]
    G.add_edges_from(zip(pp,ghost))
    V=list(G);dist=dict(nx.all_pairs_shortest_path_length(G))
    # Enumerate exactly, including the three exterior-neighbour colours.
    order=sorted(V,key=lambda v:v in ghost);cs={};rows=set()
    near=[[x for x in order[:j] if dist[v][x]<=r]
          for j,v in enumerate(order) for r in (1,1,2,3)]
    def walk(k):
        if k==len(order):
            ar=[(cs[p],cs[g],int(any(cs[x]==3 for x in [p,*G[p]])))
                for p,g in zip(pp,ghost)]
            for ds in it.product(*(range(d,2) for _,_,d in ar)):
                rows.add(tuple(ri[a,b,e] for (a,b,_),e in zip(ar,ds)))
            return
        v=order[k]
        for c in range(4):
            if all(cs[u]!=c for u in near[4*k+c]):
                cs[v]=c;walk(k+1)
    walk(0)
    return rows
def deletion(G):
    p=tuple(sorted(G[0]));F=G.copy();F.remove_node(0)
    return profile(F,p)
def orbit(t):
    return list(dict.fromkeys(frozenset(tuple(r[i] for i in p) for r in t)
                             for p in it.permutations(range(3))))
bare=profile(nx.empty_graph(1),(0,0,0))
tri=deletion(nx.complete_graph(4))
prism=orbit(deletion(nx.circular_ladder_graph(3)))
k33=deletion(nx.complete_bipartite_graph(3,3))
blob=r"""c-rlgF;0X)6o!A86?C$ZP1b@+tjr`fRK{ZC2`o4Q$Jl~mY&?O5B^FzI12fr^a0JRNEPV42fd!XnqJ`m4HaozVpU3~+113%S-_kF5bwimd?a<ZQ-th;)oh+{OGalTqX4b=o0d5f@1sfjF4uv4bLpV~Qk8?I0QhC4irBL%c-g~g3pApS<q_RBLTS(F6m|3+99pgh_j(8-v2pKU35Qn+azQP(#`de`)s}5Y^38|}3XxIij`DS}~gTOK#!6^;f29Iv?<E^R;J37J{lKyB^@_H*n#YfGA)>`5Yv14Yfsmo9X^jEZ}n3>eV*U+w%N`0^XQ#SnS<6KB6E-dIjt#-$>?r`#a;Ntl>xDGb?Dh>L;C5K@;z_D{N`xV0``LV@MB)8H^QU-bLL$NG6;Kssy$|*3&D!Ro7+%iOCh)=_Py#q5zMm7"""
raw=zlib.decompress(base64.b85decode(blob))
wb=int.from_bytes(raw[729:1458],"little")
wedge=orbit({r for r in it.product(range(18),repeat=3) if wb>>(324*r[0]+18*r[1]+r[2])&1})
T=list(map(frozenset,[bare,tri,k33,*prism,*wedge]))
assert len(prism)==len(wedge)==3 and len(bare)==178 and len(tri)==336
P=nx.petersen_graph();N=[sorted(P[u]) for u in range(10)]
edges=[(min(u,v),max(u,v)) for u,v in P.edges]
matchings=[es for es in it.combinations(edges,5) if len(set(it.chain.from_iterable(es)))==10]
assert len(matchings)==6
W=Solver(name="g4");wn=0
def var():
    global wn
    wn+=1;return wn
def one(S,ls):
    S.add_clause(ls)
    for x,y in it.combinations(ls,2):S.add_clause([-x,-y])
X=[[[var() for r in rec] for u in N[v]] for v in range(10)]
for v in range(10):
    for ls in X[v]:one(W,ls)
for v in range(10):
    for i,u in enumerate(N[v]):
        j=N[u].index(v)
        for a in range(18):
            W.add_clause([-X[v][i][a],*[X[u][j][b] for b in range(18) if ok(a,b)]])
Y=[[var() for t in T] for v in range(10)]
for v in range(10):
    for h,t in enumerate(T):
        for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
            lut={}
            for r in t:lut.setdefault((r[i],r[j]),set()).add(r[k])
            for a,b in it.product(range(18),repeat=2):
                W.add_clause([-Y[v][h],-X[v][i][a],-X[v][j][b],*[X[v][k][c] for c in lut.get((a,b),())]])
sup=np.zeros((18,18,18),np.int32)
for h,t in enumerate(T):
    for r in t:sup[r]|=1<<h
def witness(layout):
    if not W.solve(assumptions=[Y[v][h] for v,h in enumerate(layout)]):return None
    m=set(W.get_model());rr=[tuple(next(i for i,l in enumerate(ls) if l in m) for ls in x) for x in X]
    assert all(r in T[h] for r,h in zip(rr,layout))
    return rr
assert witness([0]*10) is None
import functools
@functools.lru_cache(maxsize=60000)
def relation(left,right,n):
    out=[0]*n
    for i,j in joins:
        l=left[i];r=right[j]
        while l:
            b=l&-l;l^=b;out[b.bit_length()-1]|=r
    return tuple(out)
def run(n,deadline):
    full=(1<<n)-1;S=Solver(name="m22");sn=10*n
    xx=[[1+v*n+i for i in range(n)] for v in range(10)]
    for ls in xx:one(S,ls)
    S.add_clause([-xx[0][0]])
    singles={};pairs={}
    def oneflag(v,m):
        nonlocal sn
        if not m&(m-1):return xx[v][m.bit_length()-1]
        if (v,m) not in singles:
            sn+=1;y=sn;singles[v,m]=y
            cl=[xx[v][i] for i in range(n) if m>>i&1]
            for l in cl:S.add_clause([y,-l])
            S.add_clause([-y,*cl])
        return singles[v,m]
    def pairflag(u,v,r):
        nonlocal sn
        if all(x==full for x in r):return 0
        key=(u,v,r)
        if key in pairs:return pairs[key]
        groups={}
        for i,m in enumerate(r):
            if m:groups[m]=groups.get(m,0)|(1<<i)
        if len(groups)==1:
            m,l=next(iter(groups.items()))
            if l==full:return oneflag(v,m)
            if m==full:return oneflag(u,l)
        sn+=1;y=sn;pairs[key]=y
        for m,l in groups.items():
            cl=[y]
            if l!=full:cl.append(-oneflag(u,l))
            if m!=full:cl.append(-oneflag(v,m))
            S.add_clause(cl)
        return y
    ct=0;blocks=0;seen=set()
    while time.monotonic()<deadline and S.nof_vars()<650000:
        S.conf_budget(18000)
        ans=S.solve_limited()
        if ans is None:continue
        if not ans:
            print("EXHAUSTED",n,"types",n**10-1,"labelled nonempty layouts",ct,"witnesses",blocks,"matching-product clauses",flush=True)
            S.delete();return True
        m=set(S.get_model());layout=[next(i for i,l in enumerate(ls) if l in m) for ls in xx]
        rr=witness(layout)
        if rr is None:
            print("Uncovered layout failing local tables:",layout,"includes virtual wedge:",max(layout)>=6,flush=True)
            if max(layout)<6:
                G=nx.Graph();ports={}
                for v,h in enumerate(layout):
                    if h==0:F=nx.empty_graph(1);pp=(0,0,0)
                    else:
                        B=(nx.complete_graph(4) if h==1 else nx.complete_bipartite_graph(3,3)
                           if h==2 else nx.circular_ladder_graph(3))
                        F=B.copy();p=sorted(F[0]);F.remove_node(0)
                        b=profile(F,p)
                        perm=next(q for q in it.permutations(range(3)) if frozenset(tuple(r[i] for i in q) for r in b)==T[h])
                        pp=tuple(p[i] for i in perm)
                    G.add_nodes_from((v,x) for x in F)
                    G.add_edges_from(((v,x),(v,y)) for x,y in F.edges)
                    ports.update({(v,u):(v,p) for u,p in zip(N[v],pp)})
                G.add_edges_from((ports[u,v],ports[v,u]) for u,v in edges)
                H=nx.convert_node_labels_to_integers(G,ordering="sorted")
                with Solver(name="g4") as C:
                    for u in H:
                        one(C,[4*u+i+1 for i in range(4)])
                        for v,d in nx.single_source_shortest_path_length(H,u,cutoff=3).items():
                            if u<v:
                                for i,k in enumerate((1,1,2,3)):
                                    if d<=k:C.add_clause([-4*u-i-1,-4*v-i-1])
                    print("Unrestricted full-distance SAT:",C.solve(),"graph6",nx.to_graph6_bytes(H,header=False).decode().strip(),flush=True)
            S.delete();return False
        ff={}
        for u,v in edges:
            def port(a,b):
                q=list(rr[a]);q[N[a].index(b)]=slice(None)
                return tuple(int(h)&full for h in sup[tuple(q)])
            r=relation(port(u,v),port(v,u),n)
            assert r[layout[u]]>>layout[v]&1
            ff[u,v]=pairflag(u,v,r)
        for es in matchings:
            cl=tuple(sorted(-ff[e] for e in es if ff[e]))
            if cl not in seen:S.add_clause(list(cl));seen.add(cl);blocks+=1
        ct+=1
        if ct in (100,1000,5000,20000):print("stage",n,"witnesses",ct,"time",round(time.monotonic()-start,1),flush=True)
    print("INCOMPLETE",n,ct,blocks,sn,round(time.monotonic()-start,1),flush=True)
    S.delete();return False
print("Tables bare,K4,K33,prism orientations,wedge orientations:",list(map(len,T)),flush=True)
if run(6,start+160):run(9,start+268)
```
