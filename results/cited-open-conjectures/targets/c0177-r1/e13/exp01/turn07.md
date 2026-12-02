```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from ctypes import CDLL, c_char_p, c_int
from base64 import b85encode
from zlib import compress
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Glucose4

# Recover further order-44 census inputs by crossing equal-size shores
# of cyclic 4-cuts between different seeds. This is input reconstruction;
# the packing test remains the unrestricted four-colour CNF.
def edge(a,b): return (a,b) if a<b else (b,a)
def adjacency(n,E):
    g=[[] for _ in range(n)]
    for a,b in E:
        assert a!=b
        g[a].append(b);g[b].append(a)
    assert all(len(s)==len(set(s)) for s in g)
    return tuple(tuple(sorted(s)) for s in g)
def edges(g):
    return frozenset((a,b) for a,s in enumerate(g) for b in s if a<b)
def ring(j,links):
    P=[p for p in combinations(range(5),2) if p not in [(0,1),(2,3)]]
    E=set(); ports=[]
    for i in range(5):
        ix={p:8*i+k for k,p in enumerate(P)}
        for a,b in combinations(P,2):
            if set(a).isdisjoint(b): E.add(edge(ix[a],ix[b]))
        ports.append(([ix[(2,4)],ix[(3,4)]],[ix[(0,4)],ix[(1,4)]]))
    for i in range(5):
        a,b=ports[i][1];c,d=ports[(i+1)%5][0]
        E.add(edge(a,c))
        if i<j:E.update([edge(b,40+i),edge(40+i,d)])
        else:E.add(edge(b,d))
    E.update(edge(40+a,40+b) for a,b in links)
    return adjacency(1+max(max(e) for e in E),E)
def bfs(g):
    ds=[]
    for root in range(len(g)):
        d=[-1]*len(g);d[root]=0;q=[root]
        for u in q:
            for v in g[u]:
                if d[v]<0:d[v]=d[u]+1;q.append(v)
        assert len(q)==len(g)
        ds.append(d)
    return ds
def canon(g,ds=None):
    n=len(g)
    if ds is None:ds=bfs(g)
    def rank(s):
        ix={x:i for i,x in enumerate(sorted(set(s)))}
        return [ix[x] for x in s]
    def branch(c):
        k=len(set(c))
        while k<n:
            c=rank([(c[u],*sorted(c[v] for v in g[u])) for u in range(n)])
            h=len(set(c))
            if h==k:break
            k=h
        if k==n:
            # Degree and row separators matter for nonregular fragments.
            return bytes(z for u in sorted(range(n),key=c.__getitem__)
                         for z in [len(g[u]),*sorted(c[v] for v in g[u])])
        j=min((s,t) for t,s in Counter(c).items() if s>1)[1]
        return min(branch(c[:u]+[k]+c[u+1:]) for u in range(n) if c[u]==j)
    return branch(rank([(len(g[u]),*sorted(ds[u])) for u in range(n)]))
def cuts(g):
    n=len(g);E=sorted(edges(g));ix={e:i for i,e in enumerate(E)}
    q=[0];pa={0:None};dep={0:0};tree=set()
    for u in q:
        for v in g[u]:
            if v not in pa:
                pa[v]=u;dep[v]=1+dep[u];q.append(v);tree.add(edge(u,v))
    assert len(q)==n
    sig=[0]*len(E)
    for k,(u,v) in enumerate(sorted(set(E)-tree)):
        b=1<<k;sig[ix[edge(u,v)]]=b
        while u!=v:
            if dep[u]<dep[v]:u,v=v,u
            sig[ix[edge(u,pa[u])]]|=b;u=pa[u]
    if 0 in sig or len(set(sig))<len(sig):return None
    ids={b:i for i,b in enumerate(sig)};groups=defaultdict(list)
    for i,j in combinations(range(len(E)),2):
        t=sig[i]^sig[j];k=ids.get(t,-1)
        if k>j and not(set(E[i])&set(E[j])&set(E[k])):return None
        groups[t].append((i,j))
    out=[]
    for ps in groups.values():
        for (i,j),(k,l) in combinations(ps,2):
            if j>=k:continue
            cut=frozenset((E[i],E[j],E[k],E[l]))
            shore={0};qq=[0]
            for u in qq:
                for v in g[u]:
                    if v not in shore and edge(u,v) not in cut:
                        shore.add(v);qq.append(v)
            if min(len(shore),n-len(shore))<=2:continue
            out.append((shore,set(range(n))-shore))
    return out
def graph6(g):
    h=nx.Graph();h.add_nodes_from(range(len(g)));h.add_edges_from(edges(g))
    return nx.to_graph6_bytes(h,header=False).strip()
def rup(F,P):
    db=[tuple(cl) for cl in F];count=0
    for line in P:
        if line.startswith("d "):continue
        row=list(map(int,line.split()));assert row[-1]==0 and 0 not in row[:-1]
        cl=row[:-1];truth={-x for x in cl}
        clash=any(-x in truth for x in truth)
        while not clash:
            old=len(truth)
            for c in db:
                if any(x in truth for x in c):continue
                rem=[x for x in c if -x not in truth]
                if not rem:clash=True;break
                if len(rem)==1:truth.add(rem[0])
            if old==len(truth):break
        assert clash
        count+=1
        if not cl:return count
        db.append(tuple(cl))
    raise AssertionError("no checked empty clause")
def pack(g):
    n=len(g);ds=bfs(g);F=[];R=(1,1,2,3)
    for u in range(n):
        X=[4*u+i+1 for i in range(4)]
        F.append(X);F.extend([-x,-y] for x,y in combinations(X,2))
        for v in range(u+1,n):
            F.extend([-X[i],-(4*v+i+1)] for i,r in enumerate(R) if ds[u][v]<=r)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        if not s.solve():
            P=s.get_proof()
            print("COUNTEREXAMPLE",graph6(g).decode(),len(F),rup(F,P),P,flush=True)
            raise SystemExit
        m=set(s.get_model())
    classes=[[i for i in range(4) if 4*u+i+1 in m] for u in range(n)]
    assert all(len(c)==1 for c in classes);c=[x[0] for x in classes]
    for u in range(n):
        z={u}
        for _ in range(R[c[u]]):z|={v for w in z for v in g[w]}
        assert all(c[v]!=c[u] for v in z-{u})
    h=nx.Graph();h.add_nodes_from(range(n));h.add_edges_from(edges(g))
    assert nx.is_bipartite(h.subgraph([u for u in h if c[u]<2]))
    return "".join("ABCD"[i] for i in c)
cpp=r'''
#include <cstdint>
using U=uint64_t;
struct T {
    U b[44]{};int m[44],four=0;
    bool rec(U s){
        if(!s){
            U t=(U(1)<<44)-1;int odd=0;
            while(t){
                int u=__builtin_ctzll(t),p=m[u],k=0;
                while((t>>u)&1){
                    t^=U(1)<<u;++k;
                    int v=__builtin_ctzll(b[u]&~((U(1)<<p)|(U(1)<<m[u])));
                    p=u;u=v;
                }
                odd+=k%2;
            }
            if(odd==4)four=1;
            return odd<4;
        }
        int u=__builtin_ctzll(s);
        for(U a=b[u]&s;a;a&=a-1){
            int v=__builtin_ctzll(a);m[u]=v;m[v]=u;
            if(rec(s^(U(1)<<u)^(U(1)<<v)))return true;
        }
        return false;
    }
    int check(const unsigned char*x){
        for(int i=0;i<44;++i)for(int j=0;j<3;++j)b[i]|=U(1)<<x[3*i+j];
        for(int i=0;i<44;++i)for(int j=0;j<i;++j){
            U c=b[i]&b[j];if((c&&((b[i]>>j)&1))||(c&(c-1)))return 0;
        }
        return !rec((U(1)<<44)-1)&&four;
    }
};
extern "C" int odd(const unsigned char*s){T t;return t.check(s);}
'''
# Recipes from the previous turn, always replacing two labelled edges.
recipes=[
(0,7,37,10,22,7,22,10,37),(0,2,3,15,40,2,40,3,15),
(0,5,40,9,14,5,9,14,40),(0,6,34,10,11,6,10,11,34),
(0,6,34,10,12,6,10,12,34),(0,6,34,40,41,6,41,34,40),
(1,2,4,15,40,2,40,4,15),(1,5,40,9,14,5,9,14,40),
(1,7,22,10,12,7,10,12,22),(1,7,22,40,41,7,41,22,40),
(1,21,42,25,30,21,25,30,42),(2,21,42,25,30,21,25,30,42),
(3,6,34,25,30,6,25,30,34),(3,6,34,28,30,6,28,30,34),
(3,6,34,42,43,6,43,34,42),(3,21,42,25,30,21,25,30,42),
(7,21,42,25,30,21,25,30,42),(8,21,42,25,30,21,25,30,42),
(9,21,42,25,30,21,25,30,42),(10,21,42,25,30,21,25,30,42)]
seeds=[ring(4,[(0,1),(2,3)])]
for i,a,b,c,d,e,f,h,j in recipes:
    E=edges(seeds[i]);old={edge(a,b),edge(c,d)};new={edge(e,f),edge(h,j)}
    assert old<=E and new.isdisjoint(E)
    seeds.append(adjacency(44,(E-old)|new))
initial={canon(g) for g in seeds};assert len(initial)==21
aux=[ring(4,[(0,2),(1,3)]),ring(4,[(0,3),(1,2)]),
     ring(5,[(0,1),(2,5),(3,5),(4,5)]),ring(5,[(0,2),(1,5),(3,5),(4,5)])]
poles=defaultdict(dict)
def add_poles(g):
    cc=cuts(g)
    if cc is None:return
    for sides in cc:
        for S in sides:
            ix={v:i for i,v in enumerate(sorted(S))}
            h=adjacency(len(S),[(ix[u],ix[v]) for u,v in edges(g) if u in S and v in S])
            ports=tuple(u for u in range(len(h)) if len(h[u])==2)
            assert len(ports)==4
            k=canon(h)
            if k not in poles[len(S)]:poles[len(S)][k]=(h,ports)
for g in seeds+aux:add_poles(g)
with TemporaryDirectory() as td:
    p=Path(td);(p/"odd.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC",str(p/"odd.cpp"),"-o",str(p/"odd.so")],check=True)
    lib=CDLL(str(p/"odd.so"));lib.odd.argtypes=[c_char_p];lib.odd.restype=c_int
    known=set(initial);done=set();start=monotonic();rounds=0
    while True:
        before=len(seeds);rounds+=1;count=Counter()
        print("POLES",rounds,{s:len(a) for s,a in sorted(poles.items())},flush=True)
        for n in sorted(poles):
            if n>22 or 44-n not in poles:continue
            for ka,(a,pa) in list(poles[n].items()):
                for kb,(b,pb) in list(poles[44-n].items()):
                    if n==22 and kb<ka:continue
                    if (ka,kb) in done:continue
                    done.add((ka,kb));count["pole_pairs"]+=1
                    E=edges(a)|{(u+n,v+n) for u,v in edges(b)}
                    for perm in permutations(pb):
                        g=adjacency(44,E|{(u,v+n) for u,v in zip(pa,perm)})
                        count["gluings"]+=1
                        if not lib.odd(bytes(v for ns in g for v in ns)):continue
                        count["oddness_four_girth_five_or_more"]+=1
                        k=canon(g)
                        if k in known:continue
                        cc=cuts(g)
                        if cc is None:continue
                        known.add(k);word=pack(g);seeds.append(g)
                        print("NEW",len(seeds)-1,"shore orders",n,44-n,
                              "cyclic four-cuts",len(cc),"witness",word,flush=True)
        print("ROUND",rounds,dict(count),"total",len(seeds),"seconds",round(monotonic()-start,1),flush=True)
        if before==len(seeds):break
        for g in seeds[before:]:add_poles(g)
    print("ORDER44_SEEDS_B85",b85encode(compress(b"\n".join(graph6(g) for g in seeds),9)).decode())
```
