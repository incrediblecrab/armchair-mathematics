```python
from itertools import combinations as comb, combinations_with_replacement as cwr
from collections import Counter
from functools import lru_cache
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
from shutil import which
import ctypes as ct
import numpy as np
from pysat.solvers import Solver

# The only remaining shore graph is K5. Split by the MAXIMUM number
# of private edges on a transversal: 0 or 1. In case 1 fix edge 5--6.
# Add nondomination of every named nonclique 2+3, not just of fours.
# Use all ten vacancy pairs simultaneously. Rebase the type and winning-
# state bounds whenever an eleventh vertex is another private witness.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
using R=vector<U>;
int single[1024][32],dob[64][16];
int lo(int x){return __builtin_ctz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
int code(const int*h,int S){
 int e=0,b=1;while(S){int i=lo(S);S&=S-1;for(int z=S;z;z&=z-1,b*=2)if(h[i]&(z&-z))e|=b;}return e;}
int dep(int m,int s){int a=0;for(;s;s&=s-1,m>>=1)if(m&1)a|=s&-s;return a;}
int proj(int m,int s){int a=0,b=1;for(;s;s&=s-1,b*=2)if(m&(s&-s))a|=b;return a;}
extern "C" void init(){
 array<int,6>x={0,1,2,3,4,5};
 do{if(x[0]<x[5]){
 int h[6]={};for(int i=1;i<6;i++){h[x[i]]|=1<<x[i-1];h[x[i-1]]|=1<<x[i];}
 single[code(h,31)][h[5]]=1;if(h[4]&32)dob[code(h,15)][h[4]&15]|=1<<(h[5]&15);
 }}while(next_permutation(x.begin(),x.end()));
 int n=0,m=0;for(auto&r:single)for(int a:r)n+=a;for(auto&r:dob)for(int a:r)m+=pc(a);assert(n==360&&m==120);}
extern "C" void filt(int n,const int*h,unsigned char*t,int inc){
 int M=1<<n;
 for(int S=1;S<M;S++)if(pc(S)==5&&(!inc||(S&(M/2)))){
 auto&r=single[code(h,S)];int free=(M-1)^S;
 for(int a=0;a<32;a++)if(r[a]){int fix=dep(a,S);for(int z=free;;z=(z-1)&free){t[fix|z]=0;if(!z)break;}}}}
extern "C" int sets(int n,const int*h,int*out){
 int M=1<<n,k=0;for(int S=1;S<M;S++)if(pc(S)==4||pc(S)==5){
 int dom=S;bool clique=true;for(int z=S;z;z&=z-1){int i=lo(z);dom|=h[i];clique&=((S&~(h[i]|(1<<i)))==0);}
 if(dom!=M-1||(pc(S)==5&&clique))continue;
 for(int a=(S-1)&S;a;a=(a-1)&S){if(pc(S)==5&&pc(a)!=2)continue;
 int b=S^a,z=a;for(;z;z&=z-1)if((h[lo(z)]&b)!=b)break;if(!z){out[k++]=S;break;}}}return k;}
void put(R&r,int i){r[i/64]|=U(1)<<(i%64);}
extern "C" int game(int n,const int*h,int Mv,const int*u,const unsigned char*cap,unsigned char*out){
 int V=n+Mv,L=(V+63)/64,M=1<<n;vector<R>N(V,R(L));R outside(L);
 for(int i=0;i<n;i++)N[i][0]=h[i]|(1<<i);
 for(int i=n;i<V;i++){put(outside,i);for(int z=u[i-n];z;z&=z-1)put(N[lo(z)],i);}
 for(int i=n;i<V;i++){N[i]=outside;N[i][0]|=u[i-n];}
 for(int S=1;S<M;S++)if(pc(S)==4){auto&r=dob[code(h,S)];bool any=false;for(int x:r)any|=bool(x);if(!any)continue;
 array<vector<int>,16>grp;array<R,16> rs;for(auto&v:rs)v.assign(L,0);
 for(int i=n;i<V;i++){int a=proj(u[i-n],S);grp[a].push_back(i);put(rs[a],i);}
 for(int a=0;a<16;a++)if(r[a]&&!grp[a].empty()){
 R ban(L);for(int z=r[a];z;z&=z-1)for(int k=0;k<L;k++)ban[k]|=rs[lo(z)][k];
 for(int i:grp[a])for(int k=0;k<L;k++)N[i][k]&=~ban[k];}}
 int id[13][13][13]={};vector<array<int,3>> cc;vector<R>T;
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++){
 int j=cc.size();id[a][b][c]=j;cc.push_back({a,b,c});R v(L);
 for(int i=0;i<V;i++)if(cap[j*V+i]&& !(((N[a][i/64]|N[b][i/64]|N[c][i/64])>>(i%64))&1))put(v,i);
 if(none_of(v.begin(),v.end(),[](U w){return w!=0;}))return 0;T.push_back(move(v));}
 vector<vector<int>> dst(cc.size());vector<int>mark(cc.size(),-1);
 for(int i=0;i<(int)cc.size();i++){auto[a,b,c]=cc[i];
 for(int x=h[a]|(1<<a);x;x&=x-1)for(int y=h[b]|(1<<b);y;y&=y-1)for(int z=h[c]|(1<<c);z;z&=z-1){
 int d=lo(x),e=lo(y),f=lo(z);if(d>e)swap(d,e);if(e>f)swap(e,f);if(d>e)swap(d,e);
 int j=id[d][e][f];if(mark[j]!=i){mark[j]=i;dst[i].push_back(j);}}}
 vector<R>D=T;while(true){
 for(int i=0;i<(int)cc.size();i++){fill(D[i].begin(),D[i].end(),0);
 for(int k=0;k<L;k++)for(U w=T[i][k];w;w&=w-1){auto&r=N[64*k+__builtin_ctzll(w)];for(int j=0;j<L;j++)D[i][j]|=r[j];}}
 bool ch=false;for(int i=0;i<(int)cc.size();i++){U nz=0;for(int k=0;k<L;k++){U w=T[i][k];for(int d:dst[i]){w&=D[d][k];if(!w)break;}
 ch|=w!=T[i][k];T[i][k]=w;nz|=w;}if(!nz)return 0;}if(!ch)break;}
 for(int j=0;j<(int)cc.size();j++)for(int i=0;i<V;i++)out[j*V+i]=(T[j][i/64]>>(i%64))&1;return 1;}
'''
start=monotonic()
cc={n:list(cwr(range(n),3)) for n in (10,11)}
ix={n:{C:i for i,C in enumerate(v)} for n,v in cc.items()}
Q=list(comb(range(5),3))
sel={n:np.array([ix[n][C] for C in Q]) for n in cc}
rng={n:np.arange(1<<n,dtype=np.int32) for n in cc}
pi=np.arange(1024)
def ptr(a):return a.ctypes.data
def I(a):return np.ascontiguousarray(a,np.int32)
def uc(a):return np.ascontiguousarray(a,np.uint8)
def seed(p):
    h=[(31^(1<<i))|(1<<(i+5)) for i in range(5)]+[1<<i for i in range(5)]
    if p:h[5]|=64;h[6]|=32
    return I(h)
def add(h,m):
    return I([int(x)|((m>>i&1)<<len(h)) for i,x in enumerate(h)]+[m])
def applyfilter(h,t,inc):
    t=uc(t)
    L.filt(len(h),ptr(h),ptr(t),inc)
    return t
def domsets(h): 
    a=np.empty(1000,np.int32)
    return a[:L.sets(len(h),ptr(h),ptr(a))]
def game(h,u,cap):
    out=np.empty_like(cap)
    return out if L.game(len(h),ptr(h),len(u),ptr(u),ptr(cap),ptr(out)) else None
def project(mask,order):
    z=np.asarray(mask)
    return sum(((z>>int(old))&1)<<j for j,old in enumerate(order))
def rebases(h):
    # All choices of one private witness/color, with a unique canonical
    # edge orientation when there is an edge. Both endpoints may be swapped.
    from itertools import product, permutations
    n=len(h); opts=[[j for j in range(5,n) if int(h[j])&31==1<<i] for i in range(5)]
    for vs in product(*opts):
        E=[(i,j) for i,j in comb(range(5),2) if int(h[vs[i]])>>vs[j]&1]
        if len(E)>1:yield -1,None;return
        if E:
            a,b=E[0]
            colors=(a,b)+tuple(i for i in range(5) if i not in (a,b))
        else:colors=tuple(range(5))
        yield len(E),colors+tuple(vs[i] for i in colors)
@lru_cache(None)
def rcache(n,O):
    Oo=np.array(O)
    ids=np.array([ix[n][tuple(sorted(map(int,Oo[list(C)])))] for C in cc[10]])
    return ids,project(rng[n],O)
def maps(h,O,u):
    n=len(h);ids,pr=rcache(n,O)
    named=np.array([O.index(i) if i in O else 10+int(project(int(h[i]),O)) for i in range(n)])
    return ids,np.r_[named,10+pr[u]]
def symtables(data):
    from itertools import permutations
    for p,(t,cap) in data.items():
        t0=t.copy();c0=cap.copy()
        for g in permutations(range(5)):
            if p and set(g[:2])!={0,1}:continue
            O=g+tuple(i+5 for i in g)
            ids,pr=rcache(10,O)
            t&=t0[pr]
            cells=np.r_[np.argsort(O),10+pr]
            cap[ids,:]&=c0[:,cells]
def ext(h,t,data,case):
    n=len(h);out=t.copy();re=list(rebases(h))
    if any(p not in data for p,O in re):return None,None,None
    for p,O in re:
        _,pr=rcache(n,O)
        out&=data[p][0][pr]
    # The next vertex can itself replace a private witness. Check the
    # edge-count bound for every old transversal with that replacement.
    for p,O in re:
        _,pr=rcache(n,O)
        for i in range(5):
            z=(pr&31)==1<<i
            v=(pr>>5)&(31^(1<<i))
            good=(v==0)|((v&(v-1))==0)
            if case==0 or (p and i>=2):good=(v==0)
            out[z]&=good[z]
    u=I(np.flatnonzero(out))
    cap=np.ones((len(cc[n]),n+len(u)),np.uint8)
    for p,O in re:
        ids,pr=maps(h,O,u)
        cap[ids,:]&=data[p][1][:,pr]
    return u,cap,re
def obs(S,h,u,F,gate):
    cond=[-gate] if gate else []
    sets={tuple(map(int,np.unique(u[(u&D)==0]&1023)+1)) for D in domsets(h)}
    for j in np.flatnonzero(~F[:,:len(h)].any(axis=1)):
        sets.add(tuple(map(int,np.unique(u[F[j,len(h):]!=0]&1023)+1)))
    for a in sets:
        if gate not in a:S.add_clause(cond+list(a))
def nxt(S,w,rr,near,pr,F,ss):
    for j,iz in enumerate(ss):
        dest=w[j,np.unique(pr[near&(F[iz]!=0)])].tolist()
        assert 0 not in dest
        for k,r in rr:
            if k!=j and w[k,r]:S.add_clause([-int(w[k,r])]+dest)
def study(case):
    data={p:[applyfilter(seed(p),rng[10]%32!=0,0),np.ones((220,1034),np.uint8)] for p in range(case+1)}
    tally=Counter()
    for sweep in range(1,20):
        if monotonic()-start>240:break
        symtables(data)
        changes=0
        for p in list(data):
            if monotonic()-start>240:break
            h=seed(p);old,oc=data[p]
            u,cap,re=ext(h,old,data,case)
            F=game(h,u,cap)
            if F is None or any(not np.any((u&d)==0) for d in domsets(h)):
                print("case",case,"seed",p,"closed directly, sweep",sweep,flush=True)
                del data[p];changes+=1;continue
            t=np.zeros(1024,np.uint8);t[u]=1
            dense=np.zeros_like(oc);dense[:,:10]=F[:,:10];dense[:,10+u]=F[:,10:]
            data[p]=[t,dense.copy()]
            pr=np.r_[np.arange(10),10+u]
            w=np.zeros((10,1034),np.int32)
            ii,jj=np.nonzero(dense[sel[10]])
            w[ii,jj]=1025+np.arange(len(ii))
            use=set(map(int,jj))
            with Solver(name='g4') as S:
                obs(S,h,u,F,0)
                for k in range(10):S.add_clause(w[k,w[k]!=0].tolist())
                for k,r in zip(ii,jj):
                    if r>=10:S.add_clause([-int(w[k,r]),int(r)-9])
                for r in range(10):
                    nr=np.r_[[bool((int(h[r])|1<<r)>>i&1) for i in range(10)],(u&(1<<r))!=0]
                    nxt(S,w,[(z,r) for z in range(10)],nr,pr,F,sel[10])
                num=0
                for m in sorted(map(int,u),key=lambda m:(10+m not in use,m)):
                    if monotonic()-start>246:break
                    g=add(h,m)
                    v=applyfilter(g,np.tile(t,2),1)
                    uu,ac,rb=ext(g,v,data,case)
                    Y=None
                    if uu is not None and not any(not np.any((uu&d)==0) for d in domsets(g)):
                        Y=game(g,uu,ac)
                    num+=1;tally["children"]+=1
                    if Y is None:
                        S.add_clause([-m-1]);dense[:,10+m]=0
                    else:
                        ids,proj=maps(g,tuple(range(10)),uu)
                        dense[:,10+m]&=Y[ids,10]
                        obs(S,g,uu,Y,1+m)
                        seen=np.zeros(1024,bool);seen[m]=True;seen[uu&1023]=True
                        for q in u[~seen[u]]:S.add_clause([-m-1,-int(q)-1])
                        for k,iz in enumerate(sel[11]):
                            possible=np.zeros(1034,bool);possible[proj[Y[iz]!=0]]=True
                            for q in w[k,(~possible)&(w[k]!=0)]:
                                S.add_clause([-m-1,-int(q)])
                            if w[k,10+m] and not Y[iz,10]:S.add_clause([-int(w[k,10+m])])
                        if 10+m in use:
                            nr=np.r_[[bool(m>>i&1) for i in range(10)],True,(uu&1024)!=0]
                            nxt(S,w,[(z,10+m) for z in range(10)],nr,proj,Y,sel[11])
                    if num%24==0 and not S.solve():break
                if not S.solve():
                    print("case",case,"seed",p,"UNSAT sweep",sweep,"children",num,flush=True)
                    del data[p];changes+=1;continue
                for m in map(int,u):
                    if not S.solve(assumptions=[1+m]):t[m]=0
                for k,r in zip(ii,jj):
                    if not S.solve(assumptions=[int(w[k,r])]):dense[sel[10][k],r]=0
                changes+=int(np.any(t!=old) or np.any(dense!=oc))
                data[p]=[t,dense]
                print("case",case,"seed",p,"sweep",sweep,"types",int(t.sum()),
                      "Q-winning starts",list(map(int,dense[sel[10]].sum(axis=1))),
                      "children",num,flush=True)
        if case not in data:
            print("MAXIMUM",case,"ELIMINATED",dict(tally),flush=True);return
        if not changes:break
    print("MAXIMUM",case,"unresolved",dict(tally),"seeds",list(data),flush=True)
with TemporaryDirectory(prefix="q23_rebase_") as d:
    path=Path(d)/"q.cpp";lib=Path(d)/"q.so"
    path.write_text(cpp)
    run([which("g++") or "clang++","-O3","-shared","-fPIC","-std=c++17",str(path),"-o",str(lib)],check=True)
    L=ct.CDLL(str(lib))
    i=ct.c_int;v=ct.c_void_p
    for name,args,ret in [('init',[],None),('filt',[i,v,v,i],None),('sets',[i,v,v],i),('game',[i,v,i,v,v,v],i)]:
        f=getattr(L,name);f.argtypes=args;f.restype=ret
    L.init()
    study(0)
    study(1)
    print("seconds",round(monotonic()-start,1))
```
