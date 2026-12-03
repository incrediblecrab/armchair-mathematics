```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import sys
import networkx as nx
import numpy as np
from scipy.optimize import linprog

deadline = monotonic() + 278
def clock():
    if monotonic() >= deadline:
        raise TimeoutError

def pair(a,b):
    return (min(a,b),max(a,b))

def good(r,t,d=1):
    return (t==0 if r==1 else t>=d if r==2 else
            t<=2*d if r==3 else d<=t<=2*d)

# A cut of two kernel edges can be tested using smaller graphs. On each
# side add a length-3 path between its two ports, enforcing overlap <=2.
# The path preserves planarity by following the opposite connected side.
# Disjoint endpoints on each side follow from bridgelessness and cubicity.
# Check every corner of [0,2]^2 for the two port overlaps. Every other
# point is a convex combination of corners; the two original side
# distributions glue by conditioning on the four port-membership bits.
triples=[x for x in range(256) if x.bit_count()==3]
cutchecks=0
for s,t in ((s,t) for s in (0,2) for t in (0,2)):
    a=7
    b=next(x for x in triples if (x&a).bit_count()==s)
    for r in (1,4):
        for h in (1,4):
            assert any((c&e).bit_count()==t and
                       good(r,(a&c).bit_count()) and good(h,(b&e).bit_count())
                       for c in triples for e in triples)
            cutchecks+=1
print("Verified two-edge-cut corners:",cutchecks,flush=True)

# Also check the finite-palette path relations used in lifting the
# smaller-order enumeration to arbitrary path lengths. All endpoint
# overlaps extend at length 4; composing with one more edge preserves this.
for t in range(4):
    a=7
    b=next(x for x in triples if (a&x).bit_count()==t)
    reachable={a}
    for k in range(1,6):
        reachable={y for y in triples if any(not x&y for x in reachable)}
        assert (b in reachable)==(good(k,t) if k<4 else True)

# Smaller-order results apply to arbitrary simple triangle-free planar
# subcubic pieces: glue their blocks at cut vertices. A noncycle
# 2-connected block suppresses to a loopless cubic kernel; replace paths
# longer than 3 by length 3, then extend the original paths. Cycles of
# length >=4 have an (8,3)-coloring (use the path reachability above).
#
# A kernel bridge is handled by aligning the endpoint palettes on its two
# smaller sides. The verified cut test handles bridgeless but not
# 3-edge-connected kernels. For order >2, 3-edge-connected cubic
# multigraphs are simple and 3-vertex-connected: a separating pair either
# gives a cut of <=2 edges, or leaves two components with three incident
# edges each, in which case taking a component with its majority port
# still gives a cut of size <=2.
#
# Generate the remaining kernels as duals of all simple sphere
# triangulations, splitting vertices around their cyclic links. Conversely
# contract an edge in no separating triangle: if a separating triangle
# exists, choose an edge incident to an interior vertex of an innermost
# such triangle. This gives a smaller simple triangulation down to K4.
def triangulations(vmax):
    level=[nx.complete_graph(4)]
    for v in range(4,vmax):
        buckets=defaultdict(list)
        for H in level:
            clock()
            ok,emb=nx.check_planarity(H)
            assert ok
            for u in H:
                L=list(emb.neighbors_cw_order(u))
                for i,j in combinations(range(len(L)),2):
                    G=H.copy()
                    G.add_edges_from(((u,v),(L[i],v),(L[j],v)))
                    for w in L[i+1:j]:
                        G.remove_edge(u,w)
                        G.add_edge(v,w)
                    key=tuple(sorted((G.degree(x),tuple(sorted(G.degree(y) for y in G[x])))
                                     for x in G))
                    if not any(nx.is_isomorphic(G,F) for F in buckets[key]):
                        buckets[key].append(G)
        level=[G for part in buckets.values() for G in part]
    return level

def dual(H):
    ok,emb=nx.check_planarity(H)
    assert ok
    face={}
    k=0
    for u in H:
        for v in H[u]:
            if (u,v) in face:continue
            cycle=emb.traverse_face(u,v)
            assert len(cycle)==3
            for i,a in enumerate(cycle):
                face[a,cycle[(i+1)%3]]=k
            k+=1
    G=nx.Graph()
    G.add_edges_from((face[u,v],face[v,u]) for u,v in H.edges())
    assert len(G)==k and all(d==3 for _,d in G.degree())
    return G

# For a direct pattern D with disconnected spanning graph, independently
# color the pieces induced by its components, retaining paths internal to
# each component. Each piece has fewer branch vertices. Every crossing
# path is nondirect, with overlap 8*(3/8)^2=9/8, satisfying both tests.
# Thus only connected, spanning, triangle-free D need explicit LP tests.
C=r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t U;
typedef uint64_t Q;
#define NN 18
#define MM 27
#define PP 128
static int n,m,np,nt,A[MM],B[MM],T[MM],adj[NN][3],ej[NN][3],deg[NN];
static int val[56],R[MM],ddg[NN],chosen[NN],budget,ready;
static U inc[NN],lut[PP][4][256];
static Q canon[128],ok[5][56];
static int pc(Q x){return __builtin_popcountll(x);}
static int good(int r,int t){return r==1?t==0:r==2?t>=1:r==3?t<=2:t>=1&&t<=2;}
void setup(int N,int M,int *P,int *edges,int *perms,int pa,int *tri,int tr){
    n=N;m=M;np=pa;nt=tr;if(n>NN||m>MM||pa>PP)abort();
    memset(inc,0,sizeof(inc));memset(deg,0,sizeof(deg));
    memcpy(T,tri,nt*sizeof(int));
    for(int i=0;i<m;i++){
        int u=A[i]=edges[2*i],v=B[i]=edges[2*i+1];
        inc[u]|=1u<<i;inc[v]|=1u<<i;
        adj[u][deg[u]]=v;ej[u][deg[u]++]=i;
        adj[v][deg[v]]=u;ej[v][deg[v]++]=i;
    }
    for(int j=0;j<np;j++)for(int k=0;k<(m+7)/8;k++){
        U *p=lut[j][k];p[0]=0;
        for(int x=1;x<256;x++){
            int i=8*k+__builtin_ctz((unsigned)x);
            p[x]=p[x&(x-1)]|(i<m?1u<<perms[j*m+i]:0);
        }
    }
    if(ready)return;
    ready=1;int h=0;
    for(int x=0;x<256;x++)if(pc(x)==3)val[h++]=x;
    for(int i=0;i<56;i++){
        for(int p=0;p<128;p++)
            if(!((val[i]>>1)&~val[i]&~p&127))canon[p]|=(Q)1<<i;
        for(int j=0;j<56;j++)for(int r=1;r<=4;r++)
            if(good(r,pc(val[i]&val[j])))ok[r][i]|=(Q)1<<j;
    }
}
static int dfs(Q *dom,U left,int p){
    if(!left)return 1;
    if(--budget<0)return -1;
    int score=10000,u=-1;
    for(U s=left;s;s&=s-1){
        int v=__builtin_ctz(s),z=8*pc(dom[v]&canon[p])-ddg[v];
        if(z<score){score=z;u=v;}
    }
    left^=1u<<u;
    for(Q opts=dom[u]&canon[p];opts;opts&=opts-1){
        int j=__builtin_ctzll(opts),x=val[j],skip=0;
        Q ds[NN];memcpy(ds,dom,n*sizeof(Q));
        for(int k=0;k<deg[u];k++){
            int v=adj[u][k];
            if((left>>v&1)&&!(ds[v]&=ok[R[ej[u][k]]][j])){skip=1;break;}
        }
        if(skip)continue;
        chosen[u]=x;
        int ret=dfs(ds,left,p|((x^(x>>1))&127));if(ret)return ret;
    }
    return 0;
}
static int solve(int lim){
    Q dom[NN];for(int i=0;i<n;i++)dom[i]=((Q)1<<56)-1;
    budget=lim;
    int ret=dfs(dom,(1u<<n)-1,0);
    if(ret==1){
        for(int i=0;i<n;i++)if(pc(chosen[i])!=3)abort();
        for(int i=0;i<m;i++)if(!good(R[i],pc(chosen[A[i]]&chosen[B[i]])))abort();
    }
    return ret;
}
int mixed(int *r,int lim){
    memcpy(R,r,m*sizeof(int));memset(ddg,0,sizeof(ddg));
    for(int i=0;i<m;i++)if(R[i]==1){ddg[A[i]]++;ddg[B[i]]++;}
    return solve(lim);
}
int batch(int lo,int hi,int *bad,int *total){
    int count=0;*total=0;
    for(U D=lo;D<(U)hi;D++){
        if(pc(D)<n-1)continue;
        int skip=0;
        for(int j=0;j<nt;j++)if((D&T[j])==(U)T[j]){skip=1;break;}
        if(skip)continue;
        for(int j=0;j<n;j++)if(!(D&inc[j])){skip=1;break;}
        if(skip)continue;
        for(int j=0;j<np;j++){
            U im=lut[j][0][D&255]|lut[j][1][D>>8&255]|
                 lut[j][2][D>>16&255]|lut[j][3][D>>24&255];
            if(im<D){skip=1;break;}
        }
        if(skip)continue;
        U seen=1,todo=1;
        while(todo){
            int u=__builtin_ctz(todo);todo&=todo-1;
            for(int k=0;k<3;k++)if((D>>ej[u][k])&1){
                U bit=1u<<adj[u][k];if(!(seen&bit)){seen|=bit;todo|=bit;}
            }
        }
        if(pc(seen)!=n)continue;
        for(int i=0;i<n;i++)ddg[i]=pc(D&inc[i]);
        for(int i=0;i<m;i++)R[i]=(D>>i&1)?1:4;
        ++*total;if(solve(1000)!=1)bad[count++]=D;
    }
    return count;
}
"""
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
def ints(x):return np.ascontiguousarray(x,dtype=np.int32)

def failure(n,P,L):
    G=nx.Graph()
    G.add_nodes_from(range(n))
    for (a,b),length in zip(P,L):
        path=[a]+list(range(len(G),len(G)+length-1))+[b]
        for x,y in zip(path,path[1:]):
            assert x!=y and not G.has_edge(x,y)
            G.add_edge(x,y)
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values())==3
    maximal=list(nx.find_cliques(nx.complement(G)))
    M=np.zeros((len(maximal),len(G)))
    for i,S in enumerate(maximal):M[i,S]=1
    res=linprog(-np.ones(len(G)),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert res.success
    q=[Fraction(float(x)).limit_denominator(10**7) for x in res.x]
    d=lcm(*(x.denominator for x in q))
    w=[int(x*d) for x in q]
    cl=[(1<<v)|sum(1<<z for z in G[v]) for v in G]
    @lru_cache(None)
    def mw(s):
        if not s:return 0
        b=s&-s;v=b.bit_length()-1
        return max(mw(s^b),w[v]+mw(s&~cl[v]))
    A=mw((1<<len(G))-1);W=sum(w)
    assert min(w)>=0 and A==max(sum(w[v] for v in S) for S in maximal)
    assert 3*W>8*A,("uncertified numerical outcome",P,L)
    print("CERTIFIED COUNTEREXAMPLE",sorted(G.edges()),w,"W,A,D",W,A,3*W-8*A,flush=True)
    raise SystemExit

def search(G,st,lib):
    n=len(G);P=sorted(pair(u,v) for u,v in G.edges());m=len(P)
    idx={e:i for i,e in enumerate(P)}
    T=[sum(1<<idx[e] for e in combinations(t,2)) for t in combinations(range(n),3)
       if all(e in idx for e in combinations(t,2))]
    perms=sorted({tuple(idx[pair(g[u],g[v])] for u,v in P)
                  for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
    lib.setup(n,m,ints([]),ints(P),ints(perms),len(perms),ints(T),len(T))
    terms=[(1,0)]
    for t in T:terms += [(-s,b|t) for s,b in terms]
    burn=0
    for p in perms:
        unused=set(range(m));cycles=[]
        while unused:
            i=next(iter(unused));c=0
            while i in unused:
                unused.remove(i);c|=1<<i;i=p[i]
            cycles.append(c)
        burn+=sum(s*3**sum(not (c&b) for c in cycles) for s,b in terms)
    assert burn%len(perms)==0
    pop=np.arange(1<<n)
    V0=(pop>>np.arange(n)[:,None])&1
    def lp(r):
        avail=np.ones(1<<n,dtype=bool)
        for (u,v),z in zip(P,r):
            if z==1:avail&=(V0[u]&V0[v])==0
        masks=pop[avail]
        V=V0[:,avail]
        ub=[];rhs=[]
        for (u,v),z in zip(P,r):
            if z in (2,4):ub.append(-V[u]*V[v]);rhs.append(-1)
            if z in (3,4):ub.append(V[u]*V[v]);rhs.append(2)
        res=linprog(np.zeros(len(masks)),A_eq=np.vstack((np.ones(len(masks)),V)),
                    b_eq=[8]+[3]*n,A_ub=ub or None,b_ub=rhs or None,method="highs-ds")
        if res.status==2:return False
        assert res.success,res.message
        x={int(s):Fraction(float(a)).limit_denominator(10**7)
           for s,a in zip(masks,res.x) if a>0}
        d=lcm(*(a.denominator for a in x.values()))
        atoms={s:int(a*d) for s,a in x.items()}
        def mass(mask):return sum(a for s,a in atoms.items() if s&mask==mask)
        assert all(a>=0 for a in atoms.values()) and mass(0)==8*d
        assert all(mass(1<<v)==3*d for v in range(n))
        assert all(good(z,mass((1<<u)|(1<<v)),d) for (u,v),z in zip(P,r))
        st["max_denominator"]=max(st["max_denominator"],d)
        return True
    def visit(r,initial):
        clock()
        if lib.mixed(ints(r),25000)==1:
            st["retry_integer" if initial else "split_integer"]+=1
            return
        if lp(r):
            st["common_rational" if initial else "split_rational"]+=1
            return
        if initial:st["common_patterns_split"]+=1
        if 4 not in r:failure(n,P,r)
        i=r.index(4)
        for z in (2,3):
            s=r.copy();s[i]=z;visit(s,False)
    step=1<<16
    bad=np.empty(step,dtype=np.int32)
    total=ct.c_int()
    for lo in range(0,1<<m,step):
        clock()
        b=lib.batch(lo,min(lo+step,1<<m),bad,ct.byref(total))
        st["connected_direct_orbits"]+=total.value
        st["first_pass_integer"]+=total.value-b
        for D in bad[:b].tolist():
            visit([1 if (D>>i)&1 else 4 for i in range(m)],True)
    st["polyhedral_kernels"]+=1
    st["polyhedral_expansion_orbits_all_D"]+=burn//len(perms)

complete=12
try:
    with TemporaryDirectory() as tmp:
        so=str(Path(tmp)/("check.dylib" if sys.platform=="darwin" else "check.so"))
        cc=shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
        subprocess.run([cc,"-O3","-std=c99","-fPIC",
                        "-dynamiclib" if sys.platform=="darwin" else "-shared",
                        "-x","c","-","-o",so],input=C,text=True,check=True)
        lib=ct.CDLL(so)
        lib.setup.argtypes=[ct.c_int,ct.c_int,ptr,ptr,ptr,ct.c_int,ptr,ct.c_int]
        lib.setup.restype=None
        lib.batch.argtypes=[ct.c_int,ct.c_int,ptr,ct.POINTER(ct.c_int)]
        lib.mixed.argtypes=[ptr,ct.c_int]
        n=14
        graphs=[dual(H) for H in triangulations(n//2+2)]
        assert len(graphs)==50 and all(len(G)==n for G in graphs)
        st=Counter()
        for j,G in enumerate(graphs):
            search(G,st,lib)
            if (j+1)%10==0:
                print("PROGRESS",j+1,len(graphs),dict(st),"seconds",
                      round(monotonic()-deadline+278),flush=True)
        complete=n
        print("EXHAUSTIVE including cut and component reductions",complete,dict(st),flush=True)
except TimeoutError:
    print("Partial order excluded; largest completed order:",complete,flush=True)
```
