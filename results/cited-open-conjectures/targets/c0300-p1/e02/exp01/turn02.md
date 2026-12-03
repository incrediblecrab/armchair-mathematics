```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import sys

import networkx as nx
import numpy as np
from scipy.optimize import linprog

deadline = monotonic() + 275

def clock():
    if monotonic() >= deadline:
        raise TimeoutError

def pair(a, b):
    return (a, b) if a < b else (b, a)

em = nx.isomorphism.categorical_edge_match("k", 0)

def support(E):
    H = nx.Graph()
    for (a, b), k in Counter(E).items():
        H.add_edge(a, b, k=k)
    return H

def generate(n, old):
    buckets = defaultdict(list)
    result = []
    def add(F):
        E = tuple(sorted(pair(u, v) for u, v in F))
        H = support(E)
        key = tuple(sorted((tuple(sorted(data["k"] for data in H[v].values())),
                            tuple(sorted(nx.single_source_shortest_path_length(H,v).values())))
                           for v in H))
        if any(nx.is_isomorphic(H,K,edge_match=em) for K in buckets[key]):
            return
        buckets[key].append(H)
        if nx.check_planarity(H)[0]:
            result.append(E)
    a, b = n-2, n-1
    for E in old[n-2]:
        clock()
        for i,(u,v) in enumerate(E):
            add(E[:i]+E[i+1:]+((u,a),(a,b),(a,b),(b,v)))
            for j in range(i+1,len(E)):
                w,z = E[j]
                add(E[:i]+E[i+1:j]+E[j+1:]+((u,a),(a,v),(w,b),(b,z),(a,b)))
    # With a double edge, suppress its two ends unless their other
    # neighbors coincide. If every double edge has a common third
    # neighbor, delete this pendant triangle and suppress its attachment.
    # Otherwise, in a simple kernel delete a nonbridge and suppress its ends.
    for E in old.get(n-4,[]):
        clock()
        for i,(u,v) in enumerate(E):
            x,w,y,z = range(n-4,n)
            add(E[:i]+E[i+1:]+((u,x),(x,v),(x,w),(w,y),(w,z),(y,z),(y,z)))
    return sorted(result)

def relation(r,t,d=1):
    return (t == 0 if r == 1 else t >= d if r == 2 else
            t <= 2*d if r == 3 else d <= t <= 2*d)

# Integer points of the exact branch-subset LP can be searched in the
# equivalent representation by eight colors. Quotient by permutations of
# colors still indistinguishable on all assigned vertices.
source = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t U;
static int N,M,A[32],B[32],R[32],deg[20],nei[20][3],edge[20][3];
static int val[56],take[20],budget,ready;
static U ok[5][56],canon[128];
static int pc(U x){return __builtin_popcountll(x);}
static int good(int r,int t){return r==1?t==0:r==2?t>=1:r==3?t<=2:t>=1&&t<=2;}
void setup(int n,int m,const int *a,const int *b){
    N=n;M=m;
    if(N>20||M>32)abort();
    memset(deg,0,sizeof(deg));
    for(int i=0;i<m;i++){
        int u=A[i]=a[i],v=B[i]=b[i];
        if(deg[u]>=3||deg[v]>=3)abort();
        nei[u][deg[u]]=v;edge[u][deg[u]++]=i;
        nei[v][deg[v]]=u;edge[v][deg[v]++]=i;
    }
    if(ready)return;
    ready=1;
    int j=0;
    for(int x=0;x<256;x++)if(pc(x)==3)val[j++]=x;
    for(int i=0;i<56;i++){
        for(int p=0;p<128;p++)
            if(!((val[i]>>1)&~val[i]&~p&127))canon[p]|=(U)1<<i;
        for(int k=0;k<56;k++)for(int r=1;r<=4;r++)
            if(good(r,pc(val[i]&val[k])))ok[r][i]|=(U)1<<k;
    }
}
static int dfs(U *dom,unsigned left,int p){
    if(!left)return 1;
    if(--budget<0)return -1;
    int best=99,u=-1;
    for(unsigned s=left;s;s&=s-1){
        int v=__builtin_ctz(s),k=pc(dom[v]&canon[p]);
        if(k<best){best=k;u=v;}
    }
    left^=1u<<u;
    for(U opts=dom[u]&canon[p];opts;opts&=opts-1){
        int j=__builtin_ctzll(opts),x=val[j],skip=0;
        U dd[20];memcpy(dd,dom,N*sizeof(U));
        for(int k=0;k<deg[u];k++){
            int v=nei[u][k];
            if((left>>v&1)&&!(dd[v]&=ok[R[edge[u][k]]][j])){skip=1;break;}
        }
        if(skip)continue;
        take[u]=x;
        int ret=dfs(dd,left,p|((x^(x>>1))&127));
        if(ret)return ret;
    }
    return 0;
}
static int solve(int lim){
    U dom[20];
    for(int i=0;i<N;i++)dom[i]=((U)1<<56)-1;
    budget=lim;
    int ret=dfs(dom,(1u<<N)-1,0);
    if(ret==1){
        for(int i=0;i<N;i++)if(pc(take[i])!=3)abort();
        for(int i=0;i<M;i++)if(!good(R[i],pc(take[A[i]]&take[B[i]])))abort();
    }
    return ret;
}
int mixed(const int *r,int lim){
    memcpy(R,r,M*sizeof(int));return solve(lim);
}
void batch(const int *masks,int count,signed char *out){
    for(int j=0;j<count;j++){
        for(int i=0;i<M;i++)R[i]=(masks[j]>>i&1)?1:4;
        out[j]=(signed char)solve(1200);
    }
}
"""
i32ptr = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
i8ptr = np.ctypeslib.ndpointer(np.int8, flags="C_CONTIGUOUS")
tmp = TemporaryDirectory()
compiler = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
lib = None
if compiler:
    so = str(Path(tmp.name)/("checker.dylib" if sys.platform=="darwin" else "checker.so"))
    shared = "-dynamiclib" if sys.platform=="darwin" else "-shared"
    subprocess.run([compiler,"-O3","-std=c99","-fPIC",shared,"-x","c","-","-o",so],
                   input=source,text=True,check=True)
    lib = ct.CDLL(so)
    lib.setup.argtypes = [ct.c_int,ct.c_int,i32ptr,i32ptr]
    lib.setup.restype = None
    lib.batch.argtypes = [i32ptr,ct.c_int,i8ptr]
    lib.batch.restype = None
    lib.mixed.argtypes = [i32ptr,ct.c_int]

def exact_mwis_certificate(n,P,L):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for (u,v),bundle in zip(P,L):
        for k in bundle:
            path = [u]+list(range(len(G),len(G)+k-1))+[v]
            for a,b in zip(path,path[1:]):
                assert a!=b and not G.has_edge(a,b)
                G.add_edge(a,b)
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values())==3
    N = len(G)
    maximal = list(nx.find_cliques(nx.complement(G)))
    M = np.zeros((len(maximal),N))
    for i,S in enumerate(maximal):
        M[i,S]=1
    res=linprog(-np.ones(N),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert res.success
    q=[Fraction(float(x)).limit_denominator(10**7) for x in res.x]
    d=lcm(*(x.denominator for x in q))
    w=[int(x*d) for x in q]
    cl=[(1<<v)|sum(1<<u for u in G[v]) for v in range(N)]
    @lru_cache(None)
    def mw(s):
        if not s:return 0
        bit=s&-s
        v=bit.bit_length()-1
        return max(mw(s^bit),w[v]+mw(s&~cl[v]))
    W=sum(w); A=mw((1<<N)-1)
    assert min(w)>=0 and A==max(sum(w[v] for v in S) for S in maximal)
    assert 3*W>8*A, ("uncertified numerical infeasibility",P,L)
    print("CERTIFIED COUNTEREXAMPLE",sorted(G.edges()),w,"W,A,D",W,A,3*W-8*A,flush=True)
    raise SystemExit

def search(E,st):
    H=support(E)
    P=sorted(set(E)); n=len(H); m=len(P)
    K=[E.count(e) for e in P]
    idx={e:i for i,e in enumerate(P)}
    T=[sum(1<<idx[e] for e in combinations(t,2)) for t in combinations(range(n),3)
       if all(e in idx for e in combinations(t,2))]
    perms={tuple(idx[pair(g[u],g[v])] for u,v in P)
           for g in nx.isomorphism.GraphMatcher(H,H,edge_match=em).isomorphisms_iter()}
    X=np.arange(1<<m,dtype=np.int32)
    keep=np.ones(len(X),dtype=bool)
    for t in T: keep &= (X&t)!=t
    fixed_sum=0
    for p in perms:
        cycles=[]
        unseen=set(range(m))
        while unseen:
            i=next(iter(unseen)); c=0
            while i in unseen:
                unseen.remove(i); c |= 1<<i; i=p[i]
            cycles.append(c)
        # Burnside on the full length assignments; use inclusion-exclusion
        # on triangles whose three bundles all contain a direct edge.
        terms=[(1,0)]
        for t in T: terms += [(-sgn,forced|t) for sgn,forced in terms]
        fixed_sum+=sum(sgn*prod(K[(c&-c).bit_length()-1]+2
                                 for c in cycles if not c&forced)
                       for sgn,forced in terms)
        if len(cycles)==m: continue
        image=np.zeros_like(X)
        for start in range(0,m,8):
            bs=p[start:start+8]
            lut=np.array([sum(1<<b for j,b in enumerate(bs) if z>>j&1)
                          for z in range(1<<len(bs))],dtype=np.int32)
            image |= lut[(X>>start)&(len(lut)-1)]
        keep &= X<=image
    assert fixed_sum%len(perms)==0
    reps=X[keep]
    out=np.full(len(reps),-1,dtype=np.int8)
    if lib:
        lib.setup(n,m,np.array([a for a,b in P],np.int32),np.array([b for a,b in P],np.int32))
        for j in range(0,len(reps),2048):
            clock()
            lib.batch(reps[j:j+2048],len(reps[j:j+2048]),out[j:j+2048])
    st["common_integer"]+=int(np.sum(out==1))
    st["common_integer_exhaustively_impossible"]+=int(np.sum(out==0))
    V0=(np.arange(1<<n)>>np.arange(n)[:,None])&1
    def lp(r):
        avail=np.ones(1<<n,dtype=bool)
        for (u,v),z in zip(P,r):
            if z==1: avail &= (V0[u]&V0[v])==0
        masks=np.flatnonzero(avail)
        V=V0[:,avail]
        eq=np.vstack((np.ones(len(masks)),V))
        ub=[]; rhs=[]
        for (u,v),z in zip(P,r):
            both=V[u]*V[v]
            if z in (2,4): ub.append(-both);rhs.append(-1)
            if z in (3,4): ub.append(both);rhs.append(2)
        res=linprog(np.zeros(len(masks)),A_eq=eq,b_eq=[8]+[3]*n,
                    A_ub=ub or None,b_ub=rhs or None,method="highs-ds")
        if res.status==2:return False
        assert res.success,res.message
        atoms={int(s):Fraction(float(a)).limit_denominator(10**7)
               for s,a in zip(masks,res.x) if a>0}
        d=lcm(*(x.denominator for x in atoms.values()))
        atoms={s:int(x*d) for s,x in atoms.items()}
        def mass(mask):return sum(a for s,a in atoms.items() if s&mask==mask)
        assert all(x>=0 for x in atoms.values()) and mass(0)==8*d
        assert all(mass(1<<v)==3*d for v in range(n))
        assert all(relation(z,mass((1<<u)|(1<<v)),d) for (u,v),z in zip(P,r))
        st["max_LP_denominator"]=max(st["max_LP_denominator"],d)
        return True
    def visit(r,initial=False):
        clock()
        if not initial and lib and lib.mixed(np.array(r,np.int32),1200)==1:
            st["split_integer"]+=1
            return
        if lp(r):
            st["common_rational" if initial else "split_rational"]+=1
            return
        if initial:st["common_patterns_split"]+=1
        # Mixed bundles really can require both inequalities. Only singles
        # strengthened to [1,2] need branching into the actual alternatives.
        for i,(z,k) in enumerate(zip(r,K)):
            if z==4 and k==1:
                for q in (2,3):
                    a=r.copy(); a[i]=q; visit(a)
                return
        lengths=[(1,)+(3,)*(k-1) if z==1 else (2,)+(3,)*(k-1) if z==4
                 else (z,)*k for z,k in zip(r,K)]
        exact_mwis_certificate(n,P,lengths)
    for D in reps[out!=1]:
        visit([1 if D>>i&1 else 4 for i in range(m)],True)
    st["direct_orbits"]+=len(reps)
    st["expansion_orbits"]+=fixed_sum//len(perms)
    st["kernels"]+=1

old={2:[((0,1),)*3]}
complete=8
try:
    for n in (2,4,6,8,10,12):
        if n>2:old[n]=generate(n,old)
        print("GENERATED",n,len(old[n]),flush=True)
        if n<10:
            assert len(old[n])=={2:1,4:2,6:5,8:17}[n]
            continue
        st=Counter()
        for j,E in enumerate(old[n]):
            clock()
            search(E,st)
            if (j+1)%50==0:
                print("PROGRESS",n,j+1,"/",len(old[n]),"elapsed",round(monotonic()-deadline+275),flush=True)
        complete=n
        print("EXHAUSTIVE",n,dict(st),flush=True)
except TimeoutError:
    print("Partial order excluded; largest completed order:",complete,flush=True)
finally:
    tmp.cleanup()
```
