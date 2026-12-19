```python
import itertools, tempfile, pathlib, sys, shutil, importlib.util
work = pathlib.Path(tempfile.mkdtemp(prefix="fiveport-"))
src = r'''
from collections import Counter, defaultdict
from itertools import combinations, permutations
import networkx as nx

R = (1,1,2,3)
pairs = tuple(combinations(range(5), 2))
perms = tuple(permutations(range(5)))
raw = {
    "P": (5, [(i,(i+1)%5) for i in range(5)], tuple(range(5))),
    "L": (7, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,6),(4,5),(5,6)], (2,3,4,5,6)),
    "R": (7, [(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(2,3),(5,6)], (2,3,4,5,6)),
}
def graph(n,e):
    g=nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(e)
    return g

def projection(g,p):
    d=nx.multi_source_dijkstra_path_length(g,p,cutoff=3,weight=None)
    order=tuple(p)+tuple(sorted(set(d)-set(p)))
    f={v:i for i,v in enumerate(order)}
    e=tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in g.edges if u in f and v in f))
    return order,e

def seed(spec):
    n,e,p=spec
    g=graph(n,e)
    order,fe=projection(g,p)
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    todo=sorted(g,key=lambda v:(-g.degree(v),v))
    col=[-1]*n
    W=Counter()
    def rec(k):
        if k==n:
            W[bytes(col[v] for v in order)]+=1
            return
        v=todo[k]
        for c,r in enumerate(R):
            if all(col[u]!=c or d>r for u,d in ds[v].items()):
                col[v]=c
                rec(k+1)
                col[v]=-1
    rec(0)
    return len(order),fe,W

def grow(F,ij):
    n,e,W=F
    i,j=ij
    x,y=n,n+1
    g=graph(n+2,(*e,(i,x),(x,y),(y,j)))
    p=list(range(5)); p[i]=x; p[j]=y
    order,fe=projection(g,p)
    checks=[]
    for v in (x,y):
        ds=nx.single_source_shortest_path_length(g,v,cutoff=3)
        checks.append([[u for u,d in ds.items() if u<n and d<=r] for r in R])
    out=Counter()
    for w,m in W.items():
        # The only new path of length <=3 between distinct old vertices
        # that could create a conflict is i-x-y-j.
        if w[i]==w[j]==3: continue
        a,b=([c for c in range(4) if all(w[u]!=c for u in row[c])] for row in checks)
        for cx in a:
            for cy in b:
                if cx!=cy:
                    t=w+bytes((cx,cy))
                    out[bytes(t[v] for v in order)]+=m
    return len(order),fe,out

def profiles(F):
    n,e,W=F
    g=graph(n,e)
    ds=[nx.single_source_shortest_path_length(g,i,cutoff=2) for i in range(5)]
    out=Counter()
    for w,m in W.items():
        s=[]
        for i,d in enumerate(ds):
            a=min((v for u,v in d.items() if w[u]==2),default=2)
            b=min((v for u,v in d.items() if w[u]==3),default=3)
            s.append(12*w[i]+4*a+b)
        out[tuple(s)]+=m
    return out

def leftdata(F):
    buckets=defaultdict(list)
    for s,m in profiles(F).items():
        dm=sum(1<<i for i in range(5) if s[i]//12==3)
        buckets[dm].append((s,m))
    return tuple((i,j) for i,j in F[1] if j<5), buckets

def compatible(a,b):
    return a//12!=b//12 and (a%12)//4+(b%12)//4>=2 and a%4+b%4>=3

def capdata(F):
    # One bit per full cap colouring, so bit_count counts labelled witnesses.
    S=list(profiles(F).elements())
    full=(1<<len(S))-1
    allow=[[sum(1<<k for k,s in enumerate(S) if compatible(a,s[i]))
            for a in range(48)] for i in range(5)]
    D=[sum(1<<k for k,s in enumerate(S) if s[i]//12==3) for i in range(5)]
    free=full & ~(D[0]|D[1]|D[2]|D[3]|D[4])
    return set(F[1]),full,free,allow,D

def joins(left,right):
    le,buckets=left
    re,full,free,allow,D=right
    for p in perms:
        # A path crossing twice must have length 3 and both ends must
        # be D ports; its middle edge is between ports on the other side.
        ok=full
        for i,j in le:
            ok &= ~(D[p[i]]&D[p[j]])
        bad=[(1<<i)|(1<<j) for i,j in pairs if tuple(sorted((p[i],p[j]))) in re]
        h0,h1,h2,h3,h4=(allow[v] for v in p)
        total=clean=0
        for dm,rows in buckets.items():
            if any(dm&b==b for b in bad): continue
            for (a,b,c,d,e),w in rows:
                z=ok&h0[a]&h1[b]&h2[c]&h3[d]&h4[e]
                total+=w*z.bit_count()
                if not dm: clean+=w*(z&free).bit_count()
        yield p,total,clean

def rebuild(l,word,r,perm):
    n,e,p=raw[l]
    g=graph(n,e); p=list(p)
    for i,j in word:
        g.add_edges_from(((p[i],n),(n,n+1),(n+1,p[j])))
        p[i],p[j]=n,n+1; n+=2
    nr,er,pr=raw[r]
    g.add_nodes_from(range(n,n+nr))
    g.add_edges_from((n+u,n+v) for u,v in er)
    q=[n+pr[k] for k in perm]
    g.add_edges_from(zip(p,q))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    return g,set(p+q)

def independent(g,cut):
    # Enumerate ordered high classes in the FULL graph. The low classes
    # have exactly 2^components assignments iff their remainder is bipartite.
    n=len(g); allv=(1<<n)-1
    dist=dict(nx.all_pairs_shortest_path_length(g))
    def packs(r):
        N=[sum(1<<v for v in range(n) if dist[u][v]<=r) for u in range(n)]
        def gen(rem,s):
            yield s
            while rem:
                t=rem&-rem; rem-=t
                yield from gen(rem&~N[t.bit_length()-1],s|t)
        return list(gen(allv,0))
    C,D=packs(2),packs(3)
    cm=sum(1<<v for v in cut)
    tested=total=clean=0
    for c in C:
        for d in D:
            if c&d: continue
            tested+=1
            h=g.subgraph(v for v in g if not (c|d)>>v&1)
            if nx.is_bipartite(h):
                k=1<<nx.number_connected_components(h)
                total+=k
                if not d&cm: clean+=k
    return tested,total,clean
'''
(work/"fp.py").write_text(src)
sys.path.insert(0,str(work))
import fp
from collections import Counter
import networkx as nx

print("workspace",work, "generators", {x:shutil.which(x) for x in ("geng","nauty-geng","g++")},
      "pynauty",importlib.util.find_spec("pynauty") is not None,flush=True)
seeds={k:fp.seed(v) for k,v in fp.raw.items()}
caps={k:fp.capdata(f) for k,f in seeds.items()}
for depth in (0,1):
    stats=Counter(); minimum=None; maximum=0; merged={}; controls={}
    for l,F in seeds.items():
        for word in ([()] if depth==0 else [(q,) for q in fp.pairs]):
            G=F if not word else fp.grow(F,word[0])
            key=(G[0],G[1],frozenset(G[2].items()))
            if key not in merged: merged[key]=fp.leftdata(G)
            left=merged[key]
            for r,cap in caps.items():
                for p,n,nfree in fp.joins(left,cap):
                    layout=(l,word,r,p)
                    stats["layouts"]+=1
                    stats["all_colourings"]+=n
                    stats["without_port_D"]+=nfree
                    if not n:
                        stats["zero"]+=1
                        H,cut=fp.rebuild(*layout)
                        cert=fp.independent(H,cut)
                        assert cert[1:]==(0,0)
                        if not nx.is_isomorphic(H,nx.petersen_graph()):
                            print("COUNTEREXAMPLE",layout,sorted(H.edges()),"high_pairs,total,clean",cert,flush=True)
                            raise SystemExit
                        stats["Petersen"]+=1
                    else:
                        if not nfree: stats["forced_port_D"]+=1
                        if minimum is None or n<minimum[0]: minimum=(n,layout,nfree)
                        maximum=max(maximum,n)
                    if depth==0 and ((l==r=="P" and p in [(0,1,2,3,4),(0,2,4,1,3)])
                                    or (l=="L" and r=="R" and p==(0,1,3,2,4))):
                        cert=fp.independent(*fp.rebuild(*layout))
                        assert cert[1:]==(n,nfree)
                        controls[layout]=cert
    print("depth",depth,dict(stats),"front_states",len(merged),"min_positive",minimum,
          "max",maximum,"controls(high_pairs,total,no_port_D)",controls,flush=True)
```
