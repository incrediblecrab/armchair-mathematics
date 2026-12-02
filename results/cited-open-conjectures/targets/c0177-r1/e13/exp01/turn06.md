```python
from itertools import combinations, permutations
from collections import Counter, defaultdict, deque
from tempfile import TemporaryDirectory
from pathlib import Path
from ctypes import CDLL, c_int, c_char_p
import subprocess, time
import networkx as nx
from pysat.solvers import Glucose4

# Reconstruct larger census seeds offline. Start with the order-44
# oddness-four seed found last turn. Close under single matching switches
# and regluings of cyclic four-edge cuts that stay in the target class.
# Regluings here are for recovering census inputs, not obstructions.
cpp = r'''
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct Test {
    int a[44][3],mate[44],found4=0;
    U b[44]{};
    bool rec(U s) {
        if(!s){
            U rem=(U(1)<<44)-1;int odd=0;
            while(rem){
                int u=__builtin_ctzll(rem),p=mate[u],len=0;
                while((rem>>u)&1){
                    rem^=U(1)<<u;++len;
                    U z=b[u]&~((U(1)<<p)|(U(1)<<mate[u]));
                    int v=__builtin_ctzll(z);p=u;u=v;
                }
                odd+=len%2;
            }
            if(odd==4)found4=1;
            return odd<4;
        }
        int u=__builtin_ctzll(s);
        U choices=b[u]&s;
        for(;choices;choices&=choices-1){
            int v=__builtin_ctzll(choices);
            mate[u]=v;mate[v]=u;
            if(rec(s^(U(1)<<u)^(U(1)<<v)))return true;
        }
        return false;
    }
    int check(const unsigned char* x){
        for(int i=0;i<44;++i)for(int j=0;j<3;++j){
            int v=x[3*i+j];a[i][j]=v;b[i]|=U(1)<<v;
        }
        for(int i=0;i<44;++i)for(int j=0;j<i;++j){
            U c=b[i]&b[j];
            if((c&&(b[i]>>j&1))||(c&(c-1)))return 0;
        }
        U seen=1,front=1;
        while(front){
            U next=0;
            for(U f=front;f;f&=f-1)next|=b[__builtin_ctzll(f)];
            front=next&~seen;seen|=front;
        }
        if(__builtin_popcountll(seen)!=44)return 0;
        if(rec(seen))return 0;
        return found4;
    }
};
extern "C" int odd4(const unsigned char* x){Test t;return t.check(x);}
'''
def edge(u,v): return (u,v) if u<v else (v,u)
def adj(E):
    g=[[] for _ in range(44)]
    for u,v in E:
        g[u].append(v); g[v].append(u)
    assert all(len(s)==len(set(s))==3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)
def edges(g):
    return frozenset((u,v) for u,ns in enumerate(g) for v in ns if u<v)
def distances(g):
    rows=[]
    for u in range(len(g)):
        d=[-1]*len(g); d[u]=0; q=[u]
        for v in q:
            for w in g[v]:
                if d[w]<0: d[w]=1+d[v];q.append(w)
        assert len(q)==len(g)
        rows.append(d)
    return rows
def canonical(g,ds):
    def rank(s):
        ix={x:i for i,x in enumerate(sorted(set(s)))}
        return [ix[x] for x in s]
    def branch(c):
        k=len(set(c))
        while k<44:
            c=rank([(c[u],*sorted(c[v] for v in g[u])) for u in range(44)])
            h=len(set(c))
            if h==k:break
            k=h
        if k==44:
            return bytes(z for u in sorted(range(44),key=c.__getitem__) for z in sorted(c[v] for v in g[u]))
        cell=min((s,t) for t,s in Counter(c).items() if s>1)[1]
        opts=[]
        for u in range(44):
            if c[u]==cell:
                a=c.copy();a[u]=k;opts.append(branch(a))
        return min(opts)
    return branch(rank([tuple(sorted(row)) for row in ds]))
def fourcuts(g):
    # Edge signatures are columns of a binary fundamental cycle basis.
    # A set of edges is in the cut space iff its signature XOR vanishes.
    E=sorted(edges(g)); ix={e:i for i,e in enumerate(E)}
    q=[0]; p={0:None}; depth={0:0}; tree=set()
    for u in q:
        for v in g[u]:
            if v not in p:
                p[v]=u;depth[v]=depth[u]+1;q.append(v);tree.add(edge(u,v))
    assert len(q)==44
    sig=[0]*len(E)
    for k,(u,v) in enumerate(sorted(set(E)-tree)):
        b=1<<k;sig[ix[edge(u,v)]]=b
        while u!=v:
            if depth[u]<depth[v]:u,v=v,u
            sig[ix[edge(u,p[u])]]|=b;u=p[u]
    if 0 in sig or len(set(sig))<len(sig):return None
    ids={s:i for i,s in enumerate(sig)}
    pairs=defaultdict(list)
    for i,j in combinations(range(len(E)),2):
        t=sig[i]^sig[j]
        k=ids.get(t,-1)
        if k>j and not(set(E[i])&set(E[j])&set(E[k])):return None
        pairs[t].append((i,j))
    cuts=[]
    for ps in pairs.values():
        for (i,j),(k,l) in combinations(ps,2):
            if j>=k:continue
            cut=frozenset((E[i],E[j],E[k],E[l]))
            shore={0};qq=[0]
            for u in qq:
                for v in g[u]:
                    if v not in shore and edge(u,v) not in cut:
                        shore.add(v);qq.append(v)
            if min(len(shore),44-len(shore))<=2:continue
            left=[];right=[]
            for u,v in sorted(cut):
                if u not in shore:u,v=v,u
                assert u in shore and v not in shore
                left.append(u);right.append(v)
            assert len(set(left))==len(set(right))==4
            cuts.append((tuple(left),tuple(right),cut))
    return cuts
def checkproof(F,P):
    db=[tuple(cl) for cl in F]; count=0
    for line in P:
        if line.startswith("d "):continue
        row=list(map(int,line.split()));assert row[-1]==0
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
def verify_seed(g,ds):
    F=[]; R=(1,1,2,3)
    for u in range(44):
        x=[4*u+i+1 for i in range(4)]
        F.append(x);F.extend([-a,-b] for a,b in combinations(x,2))
        for v in range(u+1,44):
            F.extend([-x[i],-(4*v+i+1)] for i in range(4) if ds[u][v]<=R[i])
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        if not s.solve():
            P=s.get_proof();print("COUNTEREXAMPLE",sorted(edges(g)),checkproof(F,P),P,flush=True)
            raise SystemExit
        m=set(s.get_model())
    sets=[[i for i in range(4) if 4*u+i+1 in m] for u in range(44)]
    assert all(len(a)==1 for a in sets)
    c=[a[0] for a in sets]
    for u in range(44):
        z={u}
        for _ in range(R[c[u]]): z|={v for w in z for v in g[w]}
        assert all(c[v]!=c[u] for v in z-{u})
    h=nx.Graph();h.add_nodes_from(range(44));h.add_edges_from(edges(g))
    assert nx.is_bipartite(h.subgraph([u for u in h if c[u]<2]))
    return "".join("ABCD"[i] for i in c)
def matching_pairs(g):
    pairset=set();hist=Counter()
    def f(mask,M):
        if not mask:
            mate=dict(M);mate.update((v,u) for u,v in M)
            todo=set(range(44));od=0
            while todo:
                u=next(iter(todo));p=mate[u];n=0
                while u in todo:
                    todo.remove(u);n+=1
                    p,u=u,next(v for v in g[u] if v!=p and v!=mate[u])
                od+=n%2
            hist[od]+=1
            if od==4:pairset.update(combinations(M,2))
            return
        b=mask&-mask;u=b.bit_length()-1
        for v in g[u]:
            if mask>>v&1:
                M.append((u,v));f(mask^b^(1<<v),M);M.pop()
    f((1<<44)-1,[])
    assert min(hist)==4
    return pairset,hist

# Rebuild seed 0 from its reported graph6, using the original vertex labels.
line=b"kBjAS_?????B?I?KCAO@G???????????K??I??B??OH??@G????????????????B????g???B???CAO???C_???????????C?????????B?????I?O???K????CAO????@G@?C?????@?C??G???_A??????G?c"
with TemporaryDirectory() as td:
    p=Path(td);(p/"odd.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(p/"odd.cpp"),"-o",str(p/"odd.so")],check=True)
    lib=CDLL(str(p/"odd.so"));lib.odd4.argtypes=[c_char_p];lib.odd4.restype=c_int
    seen={}; seeds=[]; start=time.monotonic()
    def insert(E,recipe):
        g=adj(E)
        if not lib.odd4(bytes(v for ns in g for v in ns)):return
        ds=distances(g);k=canonical(g,ds)
        if k in seen:return
        cuts=fourcuts(g)
        if cuts is None:return
        word=verify_seed(g,ds);i=len(seeds);seen[k]=i;seeds.append((g,cuts))
        print("SEED",i,"from",recipe,"cyclic 4-cuts",len(cuts),"witness",word,flush=True)
    insert(frozenset(edge(u,v) for u,v in nx.from_graph6_bytes(line).edges()),"previous seed 0")
    assert len(seeds)==1
    i=0
    while i<len(seeds) and time.monotonic()-start<230:
        g,cuts=seeds[i];E=edges(g); pairs,hist=matching_pairs(g)
        for l,r,cut in cuts:
            for perm in permutations(r):
                add=frozenset(edge(u,v) for u,v in zip(l,perm))
                if add!=cut:insert((E-cut)|add,(i,"reglue",sorted(cut-add),sorted(add-cut)))
        for (a,b),(c,d) in sorted(pairs):
            old=frozenset(((a,b),(c,d)))
            for add in [frozenset((edge(a,c),edge(b,d))),frozenset((edge(a,d),edge(b,c)))]:
                if add.isdisjoint(E):insert((E-old)|add,(i,"switch",sorted(old),sorted(add)))
        print("EXPANDED",i,"factors",dict(hist),"seeds so far",len(seeds),flush=True);i+=1
    print("CLOSURE",i==len(seeds),"expanded",i,"obtained",len(seeds),"seconds",round(time.monotonic()-start,1))
```
