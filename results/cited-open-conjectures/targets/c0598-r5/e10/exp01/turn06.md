```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# A SAT variable P[m] says that an exterior vertex of type m occurs.
# W[C,r] says there is a winning robber of type r against opening C.
# The same variables must work for all three switches and all refinements
# of this seed. Satisfiability alone is NOT an evasion certificate.
native = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
using W=uint64_t;
using R=vector<W>;
int one[1024][32]={},two[64][16]={};
int lo(int x){return __builtin_ctz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
int code(const int*h,int S){
    int e=0,b=1;
    while(S){int i=lo(S);S&=S-1;for(int z=S;z;z&=z-1,b*=2)if(h[i]&(z&-z))e|=b;}
    return e;
}
int proj(int m,int S){int a=0,b=1;for(;S;S&=S-1,b*=2)if(m&(S&-S))a|=b;return a;}
int dep(int m,int S){int a=0;for(;S;S&=S-1,m>>=1)if(m&1)a|=S&-S;return a;}
extern "C" void init(){
    array<int,6>x={0,1,2,3,4,5};
    do{if(x[0]<x[5]){
        int h[6]={};
        for(int i=1;i<6;i++){h[x[i]]|=1<<x[i-1];h[x[i-1]]|=1<<x[i];}
        one[code(h,31)][h[5]]=1;
        if(h[4]&32)two[code(h,15)][h[4]&15]|=1<<(h[5]&15);
    }}while(next_permutation(x.begin(),x.end()));
    int t=0,u=0;for(auto&r:one)for(int a:r)t+=a;for(auto&r:two)for(int a:r)u+=pc(a);
    assert(t==360&&u==120);
}
extern "C" void filter(int n,const int*h,unsigned char*t,int incremental){
    int M=1<<n;
    for(int S=1;S<M;S++)if(pc(S)==5&&(!incremental||(S&(M/2)))){
        auto&r=one[code(h,S)];int free=(M-1)^S;
        for(int a=0;a<32;a++)if(r[a]){
            int fixed=dep(a,S);
            for(int z=free;;z=(z-1)&free){t[fixed|z]=0;if(!z)break;}
        }
    }
}
extern "C" int fours(int n,const int*h,int*out){
    int M=1<<n,k=0;
    for(int S=1;S<M;S++)if(pc(S)==4){
        int d=S;for(int z=S;z;z&=z-1)d|=h[lo(z)];
        if(d!=M-1)continue;
        for(int a=(S-1)&S;a;a=(a-1)&S){
            int b=S^a,z=a;
            for(;z;z&=z-1)if((h[lo(z)]&b)!=b)break;
            if(!z){out[k++]=S;break;}
        }
    }
    return k;
}
void put(R&r,int i){r[i>>6]|=W(1)<<(i&63);}
bool has(const R&r,int i){return (r[i>>6]>>(i&63))&1;}
extern "C" int fp(int n,const int*h,int Mv,const int*u,const unsigned char*cap,unsigned char*out){
    int V=n+Mv,L=(V+63)/64,M=1<<n;
    vector<R>N(V,R(L));R outside(L);
    for(int a=0;a<n;a++)for(int z=h[a]|(1<<a);z;z&=z-1)put(N[a],lo(z));
    for(int i=n;i<V;i++){put(outside,i);for(int z=u[i-n];z;z&=z-1)put(N[lo(z)],i);}
    for(int i=n;i<V;i++){N[i]=outside;N[i][0]|=u[i-n];}
    for(int S=1;S<M;S++)if(pc(S)==4){
        auto&r=two[code(h,S)];bool any=false;for(int x:r)any|=bool(x);if(!any)continue;
        array<vector<int>,16> groups;array<R,16> rs;
        for(auto&v:rs)v.assign(L,0);
        for(int i=n;i<V;i++){int a=proj(u[i-n],S);groups[a].push_back(i);put(rs[a],i);}
        for(int a=0;a<16;a++)if(r[a]&&!groups[a].empty()){
            R ban(L);for(int z=r[a];z;z&=z-1)for(int k=0;k<L;k++)ban[k]|=rs[lo(z)][k];
            for(int i:groups[a])for(int k=0;k<L;k++)N[i][k]&=~ban[k];
        }
    }
    for(int i=n;i<V;i++)assert(has(N[i],i));
    int id[12][12][12]={},oldix=0;
    vector<array<int,3>> cc;vector<R>T;
    for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++){
        id[a][b][c]=cc.size();cc.push_back({a,b,c});R v(L);
        for(int k=0;k<L;k++)v[k]=~(N[a][k]|N[b][k]|N[c][k]);
        if(V%64)v.back()&=(W(1)<<(V%64))-1;
        if(c<10){
            auto *q=cap+1034*oldix++;
            for(int i=0;i<V;i++){
                int y=i<10?i:(i<n?10+(h[10]&1023):10+(u[i-n]&1023));
                if(!q[y])v[i>>6]&=~(W(1)<<(i&63));
            }
        }
        if(none_of(v.begin(),v.end(),[](W w){return w!=0;}))return 0;
        T.push_back(move(v));
    }
    assert(oldix==220);
    vector<vector<int>> dst(cc.size());vector<int> mark(cc.size(),-1);
    for(int i=0;i<(int)cc.size();i++){
        auto [a,b,c]=cc[i];
        for(int x=h[a]|(1<<a);x;x&=x-1)for(int y=h[b]|(1<<b);y;y&=y-1)for(int z=h[c]|(1<<c);z;z&=z-1){
            int d=lo(x),e=lo(y),f=lo(z);if(d>e)swap(d,e);if(e>f)swap(e,f);if(d>e)swap(d,e);
            int j=id[d][e][f];if(mark[j]!=i){mark[j]=i;dst[i].push_back(j);}
        }
    }
    vector<R>D=T;
    while(true){
        for(int i=0;i<(int)cc.size();i++){
            fill(D[i].begin(),D[i].end(),0);
            for(int k=0;k<L;k++)for(W w=T[i][k];w;w&=w-1){
                auto&r=N[k*64+__builtin_ctzll(w)];for(int j=0;j<L;j++)D[i][j]|=r[j];
            }
        }
        bool change=false;
        for(int i=0;i<(int)cc.size();i++){
            W nz=0;
            for(int k=0;k<L;k++){W w=T[i][k];for(int j:dst[i]){w&=D[j][k];if(!w)break;}
                change|=w!=T[i][k];T[i][k]=w;nz|=w;}
            if(!nz)return 0;
        }
        if(!change)break;
    }
    for(int i=0;i<(int)cc.size();i++)for(int j=0;j<V;j++)out[i*V+j]=has(T[i],j);
    return 1;
}
'''
start=monotonic()
A,B=(0,1),(2,3,4)
sh=((0,1),(2,3),(2,4),(3,4))
ee=tuple(comb(range(5),2))
Cs=[B]+[(0,1,b) for b in B]
cc={n:list(cwr(range(n),3)) for n in (10,11)}
select={n:np.array([cc[n].index(C) for C in Cs]) for n in cc}
embed=np.array([cc[11].index(C) for C in cc[10]])
allcap=np.ones((220,1034),np.uint8)
P=np.arange(1024,dtype=np.int32)
def graph(s,p):
    h=[0]*10
    for i,j in [*product(A,B),*((i,5+i) for i in range(5)),
                *(e for k,e in enumerate(sh) if s>>k&1),
                *((i+5,j+5) for k,(i,j) in enumerate(ee) if p>>k&1)]:
        h[i]|=1<<j;h[j]|=1<<i
    return np.array(h,np.int32)
def no6(h):
    def dfs(v,f,d):
        if d==6: return True
        t=h[v]&f
        while t:
            b=t&-t;t-=b
            if dfs(b.bit_length()-1,f&~h[v]&~(1<<v),d+1): return True
        return False
    h=list(map(int,h))
    return not any(dfs(i,1023^(1<<i),1) for i in range(10))
def tr(E,g):
    d=[E.index(tuple(sorted((g[i],g[j])))) for i,j in E]
    return np.array([sum(1<<j for i,j in enumerate(d) if m>>i&1) for m in range(1<<len(E))])
can=np.full((16,1024),16384,dtype=int)
for a,b in product(permutations(A),permutations(B)):
    g=a+b
    np.minimum(can,1024*tr(sh,g)[:,None]+tr(ee,g),out=can)
@lru_cache(None)
def swap(p,i):
    v=np.full(32,p)
    for k,(a,b) in enumerate(ee):
        if i in (a,b):
            j=a+b-i
            v=(v&~(1<<k))|(((np.arange(32)>>j)&1)<<k)
    return v
def ps(x): return x.ctypes.data
def initialize(lib):
    global L
    L=ct.CDLL(str(lib))
    ptr=ct.c_void_p;I=ct.c_int
    for name,args,ret in [('init',[],None),('filter',[I,ptr,ptr,I],None),
                          ('fours',[I,ptr,ptr],I),('fp',[I,ptr,I,ptr,ptr,ptr],I)]:
        f=getattr(L,name);f.argtypes=args;f.restype=ret
    L.init()
def typed(h,t,inc):
    t=np.ascontiguousarray(t,np.uint8)
    L.filter(len(h),ps(h),ps(t),inc)
    return t
def foursets(h):
    f=np.empty(350,np.int32)
    return f[:L.fours(len(h),ps(h),ps(f))]
def solve(h,u,cap):
    out=np.empty((len(cc[len(h)]),len(h)+len(u)),np.uint8)
    return out if L.fp(len(h),ps(h),len(u),ps(u),ps(cap),ps(out)) else None
def masks(t): return np.flatnonzero(t).astype(np.int32)
def test4(f,u): return any(not np.any((u&S)==0) for S in f)
def newgraph(h,m):
    return np.array([int(v)|(((m>>i)&1)<<10) for i,v in enumerate(h)]+[m],np.int32)
def obligations(S,h,u,F,gate):
    # Every cop opening needs a winning start. Every named spanning four-
    # biclique that dominates the named graph must have an unseen witness.
    n=len(h);cond=[-gate] if gate else []
    sets=set()
    for b in foursets(h):
        sets.add(tuple(map(int,np.unique(u[(u&b)==0]&1023)+1)))
    if F is not None:
        for i in np.flatnonzero(~F[:,:n].any(axis=1)):
            sets.add(tuple(map(int,np.unique(u[F[i,n:]!=0]&1023)+1)))
    for v in sets:
        if gate not in v:S.add_clause(cond+list(v))
def addmoves(S,w,whichstates,neighbor,proj,F,sel):
    # For each of the four distinguished cop positions, all four targets
    # are legally reachable, including switches via an occupied A-vertex.
    for j in range(4):
        replies=np.unique(proj[neighbor & (F[sel[j]]!=0)])
        dest=list(map(int,w[j,replies]))
        assert 0 not in dest
        for k,r in whichstates:
            if k!=j and w[k,r]:
                S.add_clause([-int(w[k,r])]+dest)

def experiment():
    alive=np.zeros(16384,bool)
    base={}
    keys=[int(k) for k in np.unique(can) if no6(graph(*divmod(int(k),1024)))]
    assert len(keys)==135
    counts=Counter()
    for k in keys:
        s,p=divmod(k,1024);h=graph(s,p)
        t=typed(h,P%32!=0,0);u=masks(t)
        F=solve(h,u,allcap);f=test4(foursets(h),u)
        counts["game"]+=F is not None
        counts["four"]+=f
        if F is None or f:continue
        cap=np.zeros_like(allcap);cap[:,:10]=F[:,:10];cap[:,10+u]=F[:,10:]
        alive[k]=True
        base[k]=[h,t,cap]
    assert (counts["game"],counts["four"],sum(alive))==(58,45,51)
    print("baseline 135 -> 51; seed games and four-biclique counts reproduced",flush=True)
    total=Counter()
    for sweep in range(1,12):
        changed=0
        # First visit sparse private graphs, but do not assume earlier seeds survive.
        for k in list(map(int,np.flatnonzero(alive))):
            if monotonic()-start>247:break
            s,p=divmod(k,1024);h,old,cap=base[k]
            valid=alive[can[s]]
            t=old.copy()
            for i in range(5):
                z=(P&31)==(1<<i)
                t[z]&=valid[swap(p,i)[(P[z]>>5)&31]]
            u=masks(t)
            F=None if test4(foursets(h),u) else solve(h,u,cap)
            if F is None:
                alive[k]=False;changed+=1;total["direct_close"]+=1
                print("closed direct",s,p,flush=True)
                continue
            dense=np.zeros_like(cap)
            dense[:,:10]=F[:,:10];dense[:,10+u]=F[:,10:]
            cap0=dense.copy()
            project=np.r_[np.arange(10),10+u]
            w=np.zeros((4,1034),np.int32)
            ii,jj=np.nonzero(dense[select[10]])
            w[ii,jj]=1025+np.arange(len(ii))
            with Solver(name='g4') as S:
                obligations(S,h,u,F,0)
                for k0 in range(4):S.add_clause(w[k0,w[k0]!=0].tolist())
                for k0,r in zip(ii,jj):
                    if r>=10:S.add_clause([-int(w[k0,r]),int(r)-9])
                for r in range(10):
                    nr=np.r_[[bool((int(h[r])|1<<r)>>i&1) for i in range(10)],(u&(1<<r))!=0]
                    addmoves(S,w,[(z,r) for z in range(4)],nr,project,F,select[10])
                known={r for r in jj if r>=10}
                order=sorted(map(int,u),key=lambda m:(10+m not in known,m))
                sat=True;complete=True;nc=0
                for m in order:
                    if monotonic()-start>249:
                        complete=False;break
                    g=newgraph(h,m);v=typed(g,np.tile(t,2),1)
                    if (m&31).bit_count()==1:
                        i=(m&31).bit_length()-1;p1=swap(p,i)[m>>5]
                        for j in range(5):
                            if j==i:continue
                            idx=np.arange(1<<11);idx=idx[(idx&31)==1<<j]
                            val=((idx>>5)&31)&~(1<<i)|(((idx>>10)&1)<<i)
                            v[idx]&=valid[swap(int(p1),j)[val]]
                    uu=masks(v);gov=test4(foursets(g),uu)
                    Y=None if gov else solve(g,uu,cap0)
                    nc+=1;total["onepoint"]+=1
                    if Y is None:
                        S.add_clause([-m-1]);dense[:,10+m]=0
                    else:
                        dense[:,10+m]&=Y[embed,10]
                        pr=np.r_[np.arange(10),10+m,10+(uu&1023)]
                        for z,iz in enumerate(select[11]):
                            possible=np.zeros(1034,bool);possible[pr[Y[iz]!=0]]=True
                            for q in w[z,(~possible)&(w[z]!=0)]:
                                S.add_clause([-m-1,-int(q)])
                            if w[z,10+m] and not Y[iz,10]:
                                S.add_clause([-int(w[z,10+m])])
                        # If m occurs, each *other* realized type must have an
                        # extension with either edge value, or be m itself.
                        seen=np.zeros(1024,bool);seen[m]=True;seen[uu&1023]=True
                        for q in u[~seen[u]]:S.add_clause([-m-1,-int(q)-1])
                        obligations(S,g,uu,Y,m+1)
                        if 10+m in known:
                            nr=np.r_[[bool(m>>i&1) for i in range(10)],True,(uu&1024)!=0]
                            addmoves(S,w,[(z,10+m) for z in range(4)],nr,pr,Y,select[11])
                    if nc%32==0 and not S.solve():
                        sat=False;break
                if sat:sat=S.solve()
                if not sat:
                    total["SAT_close"]+=1;alive[k]=False;changed+=1
                    print("closed simultaneous obligations",s,p,"children",nc,flush=True)
                    continue
                new=t.copy()
                for m in map(int,u):
                    if not S.solve(assumptions=[1+m]):new[m]=0
                for z,r in zip(ii,jj):
                    if not S.solve(assumptions=[int(w[z,r])]):dense[select[10][z],r]=0
                delta=np.any(new!=old) or np.any(dense!=cap)
                changed+=delta
                base[k]=[h,new,dense]
                print("retained",s,p,"types",int(t.sum()),"->",int(new.sum()),
                      "B",int(cap0[select[10][0]].sum()),"->",int(dense[select[10][0]].sum()),
                      "children",nc,"complete",complete,flush=True)
        print("sweep",sweep,"remaining",int(alive.sum()),"changed",changed,"seconds",round(monotonic()-start,1),flush=True)
        if not changed or monotonic()-start>247:break
    print("totals",dict(total),"unresolved seeds",[divmod(int(k),1024) for k in np.flatnonzero(alive)])
cxx=which("g++") or which("clang++")
if cxx:
    with TemporaryDirectory(prefix="q23_joint_") as d:
        path=Path(d)/"q.cpp";lib=Path(d)/"q.so"
        path.write_text(native)
        run([cxx,"-O3","-std=c++17","-fPIC","-shared",str(path),"-o",str(lib)],check=True)
        initialize(lib)
        experiment()
else:
    print("Unresolved: native accelerator unavailable.")
```
