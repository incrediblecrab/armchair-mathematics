```python
from collections import Counter
from itertools import combinations, product, islice
from pathlib import Path
import ctypes as ct
import subprocess, tempfile
import numpy as np
import networkx as nx
from pysat.solvers import Solver

# Three-edge reconnections can cross gaps in the oddness-four two-switch closure.
# Use automorphisms of the parent to reduce equivalent triples.
src = r"""
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
#define N 44
#define BIT(i) ((U)1<<(i))
#define IDX(x) __builtin_ctzll(x)
static const U all=((U)1<<N)-1;
static U A[N]; static int M[N],bestM[N],hist[10],best,early;
static void tog(int u,int v){ A[u]^=BIT(v); A[v]^=BIT(u); }
static void load(int *E){
    memset(A,0,sizeof A); for(int i=0;i<132;i+=2) tog(E[i],E[i+1]);
}
static void enumP(U rem,U forced){
    if(!rem){
        U left=all; int odd=0;
        while(left){
            int u=IDX(left),p=M[u],n=0;
            do{
                left^=BIT(u); ++n;
                U next=A[u]&~(BIT(p)|BIT(M[u])); p=u; u=IDX(next);
            }while(left&BIT(u));
            odd+=n&1;
        }
        ++hist[odd];
        if(odd<best){best=odd; memcpy(bestM,M,sizeof M);}
        return;
    }
    int u=IDX((forced&rem)?(forced&rem):rem);
    U opts=A[u]&rem;
    while(opts){
        int v=IDX(opts); opts&=opts-1;
        U r=rem^BIT(u)^BIT(v), touch=(A[u]|A[v])&r, f=forced;
        int ok=1;
        while(touch){
            int w=IDX(touch); touch&=touch-1;
            U s=A[w]&r;
            if(!s){ok=0; break;}
            if(!(s&(s-1))) f|=BIT(w);
        }
        if(ok){M[u]=v;M[v]=u;enumP(r,f);}
        if(early && best<4) return;
    }
}
static int ball(int u){
    U a=A[u],s=a|BIT(u);
    while(a){s|=A[IDX(a)];a&=a-1;}
    return __builtin_popcountll(s)==10;
}
int summary(int *E,int *h,int *m){
    load(E); early=0; best=99; memset(hist,0,sizeof hist); enumP(all,0);
    memcpy(h,hist,sizeof hist); memcpy(m,bestM,sizeof bestM); return best;
}
int scan(int *E,int *T,int nt,int *out){
    load(E); early=1; int n=0;
    for(int q=0;q<nt;q++){
        int i=T[3*q],j=T[3*q+1],k=T[3*q+2];
        int p[6]={E[2*i],E[2*i+1],E[2*j],E[2*j+1],E[2*k],E[2*k+1]};
        U ends=0; for(int z=0;z<6;z++) ends|=BIT(p[z]);
        if(__builtin_popcountll(ends)!=6) continue;
        tog(p[0],p[1]);tog(p[2],p[3]);tog(p[4],p[5]);
        for(int z=0;z<8;z++){
            int a=p[z&1], b=p[1-(z&1)], c=p[2+((z>>1)&1)],
                d=p[3-((z>>1)&1)], e=p[4+(z>>2)], f=p[5-(z>>2)];
            if((A[b]&BIT(c))||(A[d]&BIT(e))||(A[f]&BIT(a))) continue;
            tog(b,c);tog(d,e);tog(f,a);
            if(ball(b)&&ball(d)&&ball(f)){
                best=99; memset(hist,0,sizeof hist); enumP(all,0);
                if(best==4){
                    int *o=out+6*n++;
                    o[0]=a;o[1]=b;o[2]=c;o[3]=d;o[4]=e;o[5]=f;
                }
            }
            tog(b,c);tog(d,e);tog(f,a);
        }
        tog(p[0],p[1]);tog(p[2],p[3]);tog(p[4],p[5]);
    }
    return n;
}
static int disc[N],low[N],timer,bad;
static int dfs(int u,int parent){
    disc[u]=low[u]=++timer; int size=1;
    U s=A[u];
    while(s){
        int v=IDX(s);s&=s-1;
        if(!disc[v]){
            int t=dfs(v,u);size+=t;
            if(low[v]>disc[u]&&t>1&&t<N-1) bad=1;
            if(low[v]<low[u])low[u]=low[v];
        } else if(v!=parent&&disc[v]<low[u])low[u]=disc[v];
    }
    return size;
}
int cyclic4(int *E){
    load(E);
    for(int i=0;i<66;i++){
        tog(E[2*i],E[2*i+1]);
        for(int j=i+1;j<66;j++){
            tog(E[2*j],E[2*j+1]);memset(disc,0,sizeof disc);timer=bad=0;
            int n=dfs(0,-1);
            tog(E[2*j],E[2*j+1]);
            if(n!=N||bad)return 0;
        }
        tog(E[2*i],E[2*i+1]);
    }
    return 1;
}
"""
def ed(u,v): return (min(u,v),max(u,v))

def root(a,b):
    Q=nx.petersen_graph(); L=nx.line_graph(Q)
    e0=next(e for e in L if ed(*e)==(0,1))
    D=nx.single_source_shortest_path_length(L,e0)
    G=nx.empty_graph(44); off=0; ports=[]
    for t in (a,0,b,0,0):
        B=Q.copy()
        if t:
            l=(0,1); r=min(ed(*e) for e in L if D[e]==t)
            B.remove_edges_from([l,r])
        else:
            l,r=sorted(set(Q[0])-{1}),sorted(set(Q[1])-{0})
            B.remove_nodes_from([0,1])
        pos={v:off+i for i,v in enumerate(sorted(B))}; off+=len(B)
        G.add_edges_from((pos[u],pos[v]) for u,v in B.edges())
        ports.append(([pos[v] for v in l],[pos[v] for v in r]))
    for i,(_,r) in enumerate(ports): G.add_edges_from(zip(r,ports[(i+1)%5][0]))
    return G

queue=[root(2,2),root(2,3),root(3,3)]
for par,a,b,x,y in [
    (1,1,2,28,38),(1,1,6,36,37),(1,2,7,38,28),(1,3,4,38,28),(1,3,8,38,28),
    (2,1,2,28,38),(2,1,6,36,37),(2,2,7,38,28),(2,3,4,38,28),(2,3,8,38,28),
    (2,10,18,28,38),(2,18,22,28,38),(3,2,3,28,38),(3,3,12,28,38),
    (4,1,6,36,41),(4,1,28,13,3),(9,1,6,36,41),(9,1,28,13,3)]:
    G=queue[par-1].copy()
    G.remove_edges_from([(a,b),(x,y)]); G.add_edges_from([(a,x),(b,y)])
    queue.append(G)

def signature(G):
    # Different signatures rigorously imply nonisomorphism. Use exact VF2 on ties.
    profile={u:tuple(sorted(Counter(d.values()).items()))
             for u,d in nx.all_pairs_shortest_path_length(G)}
    ids={p:i for i,p in enumerate(sorted(set(profile.values())))}
    clr={v:ids[p] for v,p in profile.items()}
    for _ in range(3):
        q={u:(clr[u],tuple(sorted(clr[v] for v in G[u]))) for u in G}
        codes={p:i for i,p in enumerate(sorted(set(q.values())))}
        clr={v:codes[p] for v,p in q.items()}
    nx.set_node_attributes(G,clr,'label')
    return tuple(sorted(profile.values())),tuple(sorted(q.values()))
nm=nx.algorithms.isomorphism.categorical_node_match('label',-1)

def certify(G,mate):
    E=sorted(ed(*e) for e in G.edges())
    line=nx.Graph(); line.add_nodes_from(E)
    for u in G: line.add_edges_from(combinations((ed(u,v) for v in G[u]),2))
    D=dict(nx.all_pairs_shortest_path_length(line,cutoff=2))
    def solve(R,nord):
        R=sorted(R); k=nord+4
        def var(i,c): return k*i+c+1
        with Solver(name='g3') as s:
            for i,e in enumerate(R):
                row=[var(i,c) for c in range(k)]
                s.add_clause(row)
                for x,y in combinations(row,2):s.add_clause([-x,-y])
                for j,f in enumerate(R[:i]):
                    d=D[e].get(f,3)
                    for c in range(k):
                        if d<=1+(c>=nord):s.add_clause([-var(i,c),-var(j,c)])
            if not s.solve():return None
            m=set(s.get_model())
            return {e:next(c for c in range(k) if var(i,c) in m) for i,e in enumerate(R)}
    P={ed(u,v) for u,v in enumerate(mate)}
    F=G.copy();F.remove_edges_from(P)
    C=[[ed(u,c[(i+1)%len(c)]) for i,u in enumerate(c)] for c in nx.cycle_basis(F)]
    assert sum(map(len,C))==44 and sum(len(c)%2 for c in C)==4
    for t,B in enumerate(islice(product(*(c for c in C if len(c)%2)),64),1):
        col=solve(P|set(B),0)
        if col is None:continue
        col={e:k+2 for e,k in col.items()}
        for c in C:
            if len(c)%2:
                i=next(i for i,e in enumerate(c) if e in B)
                c=c[i+1:]+c[:i]
            col.update({e:i%2 for i,e in enumerate(c)})
        break
    else:
        t=0;col=solve(E,2)
        if col is None:return t,'unrestricted UNSAT, not proof-checked'
    assert set(col)==set(E)
    for k in range(6):
        S={e for e in E if col[e]==k}
        U={v for e in S for v in e}
        assert len(U)==2*len(S)
        assert k<2 or {ed(*e) for e in G.subgraph(U).edges()}==S
    return t,''.join(str(col[e]) for e in E)

I=ct.c_int; PInt=ct.POINTER(I)
def ptr(a):return a.ctypes.data_as(PInt)
def epack(G):return np.array(sorted(ed(*e) for e in G.edges()),dtype=np.int32)
T=np.array(list(combinations(range(66),3)),dtype=np.int32)
def rank(t):return t[:,0]*4356+t[:,1]*66+t[:,2]
def orbit_reps(G,E):
    idx={tuple(e):j for j,e in enumerate(E)}
    gm=nx.isomorphism.GraphMatcher(G,G,node_match=nm)
    keep=np.ones(len(T),dtype=bool)
    k=rank(T)
    for a in gm.isomorphisms_iter():
        p=np.array([idx[ed(a[u],a[v])] for u,v in E],dtype=np.int32)
        keep &= k <= rank(np.sort(p[T],axis=1))
    return T[keep]

buckets={}
for G in queue:buckets.setdefault(signature(G),[]).append(G)
with tempfile.TemporaryDirectory() as tmp:
    so=Path(tmp)/'scan.so'
    subprocess.run(['cc','-x','c','-O3','-fPIC','-shared','-o',str(so),'-'],
                   input=src.encode(),check=True)
    lib=ct.CDLL(str(so))
    lib.scan.argtypes=[PInt,PInt,I,PInt];lib.summary.argtypes=[PInt,PInt,PInt]
    lib.cyclic4.argtypes=[PInt]
    out=np.empty((8*512,6),dtype=np.int32)
    for par,G in enumerate(queue,1):
        E=epack(G); triples=orbit_reps(G,E)
        for start in range(0,len(triples),512):
            chunk=triples[start:start+512]
            n=lib.scan(ptr(E),ptr(chunk),len(chunk),ptr(out))
            for vals in out[:n]:
                a,b,c,d,e,f=map(int,vals)
                H=G.copy()
                H.remove_edges_from([(a,b),(c,d),(e,f)])
                H.add_edges_from([(b,c),(d,e),(f,a)])
                bucket=buckets.setdefault(signature(H),[])
                if any(nx.is_isomorphic(H,J,node_match=nm) for J in bucket):continue
                bucket.append(H)
                HE=epack(H)
                if not lib.cyclic4(ptr(HE)):continue
                m=(I*44)();h=(I*10)()
                assert lib.summary(ptr(HE),h,m)==4
                queue.append(H)
                trial,col=certify(H,list(m))
                print('ID',len(queue),'from',par,tuple(map(int,vals)),
                      'hist',{i:x for i,x in enumerate(h) if x},'trial',trial,'colors',col,flush=True)
                if col.startswith('unrestricted UNSAT'):print('candidate',HE.tolist(),flush=True)
        print('expanded',par,'triple orbits',len(triples),'types',len(queue),flush=True)
        if len(queue)>=31:break
    print('qualified types found',len(queue),flush=True)
```
