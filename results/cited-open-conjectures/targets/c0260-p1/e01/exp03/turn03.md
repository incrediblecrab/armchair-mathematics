```python
import ctypes as ct
import shutil
import subprocess
import tempfile
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations, product, islice
import networkx as nx
from pysat.solvers import Solver

# Search the degree-preserving two-edge-switch closure of the three known types.
# Retain a graph only after checking girth, cyclic connectivity, and oddness.
src = r"""
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
#define N 44
#define BIT(i) ((U)1<<(i))
#define FIRST(x) __builtin_ctzll(x)
static U A[N], all = ((U)1<<N)-1;
static int mate[N], bestmate[N], best, hist[10], full;

static void factors(U rem) {
    if (!full && best<4) return;
    if (!rem) {
        U left=all; int odd=0;
        while(left) {
            int u=FIRST(left), prev=mate[u], len=0;
            while(left & BIT(u)) {
                left ^= BIT(u); ++len;
                U next=A[u] & ~BIT(prev) & ~BIT(mate[u]);
                prev=u; u=FIRST(next);
            }
            odd+=len%2;
        }
        ++hist[odd];
        if(odd<best) { best=odd; memcpy(bestmate,mate,sizeof mate); }
        return;
    }
    int u=FIRST(rem);
    U opts=A[u]&rem;
    while(opts) {
        int v=FIRST(opts); opts &= opts-1;
        mate[u]=v; mate[v]=u;
        factors(rem ^ BIT(u) ^ BIT(v));
        if(!full && best<4) break;
    }
}
static void toggle(int u,int v) { A[u]^=BIT(v); A[v]^=BIT(u); }
static void load(int *edges) {
    memset(A,0,sizeof A);
    for(int i=0;i<66;i++) toggle(edges[2*i],edges[2*i+1]);
}
static int girth5(void) {
    for(int i=0;i<N;i++) {
        U ball=A[i]|BIT(i), s=A[i];
        while(s) {ball|=A[FIRST(s)]; s &= s-1;}
        if(__builtin_popcountll(ball)!=10) return 0;
    }
    return 1;
}
static int disc[N],low[N],timer,bad;
static int dfs(int u,int parent) {
    disc[u]=low[u]=++timer; int size=1;
    U s=A[u];
    while(s) {
        int v=FIRST(s); s &= s-1;
        if(!disc[v]) {
            int t=dfs(v,u); size+=t;
            if(low[v]>disc[u] && t>1 && t<N-1) bad=1;
            if(low[v]<low[u]) low[u]=low[v];
        } else if(v!=parent && disc[v]<low[u]) low[u]=disc[v];
    }
    return size;
}
static int cyclic4(void) {
    int a[66],b[66],m=0;
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if(A[i]&BIT(j)) {
        a[m]=i; b[m++]=j;
    }
    for(int i=0;i<m;i++) {
        toggle(a[i],b[i]);
        for(int j=i+1;j<m;j++) {
            toggle(a[j],b[j]); memset(disc,0,sizeof disc); timer=bad=0;
            int n=dfs(0,-1);
            toggle(a[j],b[j]);
            if(n!=N || bad) {toggle(a[i],b[i]); return 0;}
        }
        toggle(a[i],b[i]);
    }
    return 1;
}
int summarize(int *edges,int *counts,int *matching) {
    load(edges); full=1; best=99; memset(hist,0,sizeof hist); factors(all);
    memcpy(counts,hist,sizeof hist); memcpy(matching,bestmate,sizeof mate);
    return best;
}
int neighbors(int *edges,int *out) {
    load(edges); int n=0;
    for(int i=0;i<66;i++) for(int j=i+1;j<66;j++) {
        int a=edges[2*i], b=edges[2*i+1], c=edges[2*j], d=edges[2*j+1];
        if(a==c || a==d || b==c || b==d) continue;
        toggle(a,b); toggle(c,d);
        for(int z=0;z<2;z++) {
            int x=z?d:c, y=z?c:d;
            if((A[a]&BIT(x)) || (A[b]&BIT(y))) continue;
            toggle(a,x); toggle(b,y);
            if(girth5()) {
                best=99; full=0; memset(hist,0,sizeof hist); factors(all);
                if(best==4 && cyclic4()) {
                    out[4*n]=a;out[4*n+1]=b;out[4*n+2]=x;out[4*n+3]=y; ++n;
                }
            }
            toggle(a,x); toggle(b,y);
        }
        toggle(a,b); toggle(c,d);
    }
    return n;
}
"""

def ed(u,v): return (min(u,v),max(u,v))

def root(a,b):
    Q=nx.petersen_graph()
    L=nx.line_graph(Q)
    e0=next(e for e in L if ed(*e)==(0,1))
    dist=nx.single_source_shortest_path_length(L,e0)
    G=nx.empty_graph(44); off=0; ports=[]
    for t in (a,0,b,0,0):
        B=Q.copy()
        if t==0:
            l,r=sorted(set(Q[0])-{1}),sorted(set(Q[1])-{0})
            B.remove_nodes_from([0,1])
        else:
            l=(0,1); r=min(ed(*e) for e in L if dist[e]==t)
            B.remove_edges_from([l,r])
        pos={v:off+i for i,v in enumerate(sorted(B))}; off+=len(B)
        G.add_edges_from((pos[u],pos[v]) for u,v in B.edges())
        ports.append(([pos[v] for v in l],[pos[v] for v in r]))
    for i,(_,r) in enumerate(ports): G.add_edges_from(zip(r,ports[(i+1)%5][0]))
    return G

def invariant(G):
    return tuple(sorted(tuple(sorted(Counter(d.values()).items()))
                        for _,d in nx.all_pairs_shortest_path_length(G)))

def witness(G,mate):
    E=sorted(ed(*e) for e in G.edges())
    line=nx.Graph()
    line.add_nodes_from(E)
    for u in G:
        line.add_edges_from(combinations((ed(u,v) for v in G[u]),2))
    distances={e:nx.single_source_shortest_path_length(line,e,cutoff=2) for e in E}
    def solve(R,nordinary):
        R=sorted(R); k=nordinary+4
        def var(i,c): return k*i+c+1
        with Solver(name='g3') as s:
            for i,e in enumerate(R):
                row=[var(i,c) for c in range(k)]
                s.add_clause(row)
                for x,y in combinations(row,2): s.add_clause([-x,-y])
                for j,f in enumerate(R[:i]):
                    d=distances[e].get(f,3)
                    for c in range(k):
                        if d<=1+(c>=nordinary): s.add_clause([-var(i,c),-var(j,c)])
            if not s.solve(): return None
            m=set(s.get_model())
            return {e:next(c for c in range(k) if var(i,c) in m) for i,e in enumerate(R)}
    P={ed(u,v) for u,v in enumerate(mate)}
    F=G.copy(); F.remove_edges_from(P)
    C=[[ed(u,c[(i+1)%len(c)]) for i,u in enumerate(c)] for c in nx.cycle_basis(F)]
    assert sum(map(len,C))==44 and sum(len(c)%2 for c in C)==4
    for t,B in enumerate(islice(product(*(c for c in C if len(c)%2)),64),1):
        col=solve(P|set(B),0)
        if col is None: continue
        col={e:k+2 for e,k in col.items()}
        for c in C:
            if len(c)%2:
                i=next(i for i,e in enumerate(c) if e in B)
                c=c[i+1:]+c[:i]
            col.update({e:i%2 for i,e in enumerate(c)})
        break
    else:
        t=0; col=solve(E,2)
        if col is None: return t,'unrestricted UNSAT, not proof-checked'
    assert set(col)==set(E)
    for k in range(6):
        S={e for e in E if col[e]==k}
        U={v for e in S for v in e}
        assert len(U)==2*len(S)
        assert k<2 or {ed(*e) for e in G.subgraph(U).edges()}==S
    return t,''.join(str(col[e]) for e in E)

I=ct.c_int
def pack(G):
    return (I*132)(*(v for e in sorted(ed(*e) for e in G.edges()) for v in e))
with tempfile.TemporaryDirectory() as tmp:
    cc=shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    if not cc:
        print('No C compiler: two-switch closure not run.')
    else:
        so=Path(tmp)/'odd.so'
        subprocess.run([cc,'-x','c','-O3','-fPIC','-shared','-o',str(so),'-'],
                       input=src.encode(),check=True)
        lib=ct.CDLL(str(so))
        lib.summarize.argtypes=lib.neighbors.argtypes=None
        buckets=defaultdict(list); queue=[]; trials=Counter()
        def register(G,desc):
            key=invariant(G)
            if any(nx.is_isomorphic(G,F) for F in buckets[key]): return
            buckets[key].append(G); queue.append(G)
            h=(I*10)(); m=(I*44)()
            assert lib.summarize(pack(G),h,m)==4
            t,col=witness(G,list(m)); trials[t]+=1
            print('ID',len(queue),'from',desc,'factor histogram',
                  {i:x for i,x in enumerate(h) if x},'trial',t,'colors',col,flush=True)
            if t==0 and col.startswith('unrestricted UNSAT'):
                print('candidate edges',sorted(ed(*e) for e in G.edges()),flush=True)
        for a,b in ((2,2),(2,3),(3,3)): register(root(a,b),('root',a,b))
        out=(I*(4*66*65))()
        for parent,G in enumerate(queue,1):
            n=lib.neighbors(pack(G),out)
            for i in range(n):
                a,b,x,y=out[4*i:4*i+4]
                H=G.copy(); H.remove_edges_from([(a,b),(x,y)]); H.add_edges_from([(a,x),(b,y)])
                register(H,(parent,a,b,x,y))
            print('expanded',parent,'qualifying labeled switches',n,'types seen',len(queue),flush=True)
        print('two-switch closure',len(queue),'coloring trials',dict(trials))
```
