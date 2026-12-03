```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from pathlib import Path
import ctypes as C, tempfile, subprocess, shutil, time, hashlib
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:i for i,p in enumerate(V)}
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*a,*b) for a,b in sorted(edges.items()) if len(b)==2]
R=np.zeros((84,45),dtype=np.int16)
for k,(a,b,c,d) in enumerate(rh): R[k,[a,b,c,d]]=[1,1,-1,-1]
inner=[ix[p] for p in V if min(*p,8-sum(p))>0]
paths=[[ix[i,0] for i in range(9)],[ix[8-i,i] for i in range(9)],[ix[0,8-i] for i in range(9)]]
D=np.zeros((3,8,45),dtype=np.int16)
for s,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[s,i,[p,q]]=[-1,1]
bs=[[i for i in range(8) if m>>i&1] for m in range(256)]
rev=[int(f"{m:08b}"[::-1],2) for m in range(256)]
pt=[tuple(reversed([p-t for t,p in enumerate(b)])) for b in bs]
@lru_cache(None)
def lr2(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; tab[i,j]=v
            total+=go(t+1)
            used[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ms=[m for m in range(1,255) if len(bs[m])==r]
    groups=defaultdict(list)
    for m in ms: groups[sum(pt[m])].append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups[sum(pt[i])+sum(pt[j])]:
                if lr2(pt[i],pt[j],pt[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
F.sort()
assert len(F)==8499
fs=[tuple(bytes.fromhex(t)) for t in
    "010180 010240 010420 010810 020220 020410 020808 040408".split()]
H=np.array([sum(D[s,bs[m]].sum(axis=0) for s,m in enumerate(f)) for f in F],dtype=np.int16)
ranks=np.array([m.bit_count() for m,b,c in F])
end=(ranks==1)|(ranks==7)
puzzles=[]
for f in fs:
    h=H[F.index(f)]
    x=linprog(np.random.default_rng(413).random(84),A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=np.flatnonzero(x>.5)
    assert len(S)==7 and np.array_equal(R[S].sum(axis=0),h)
    puzzles.append(S)

# Integral marked seed B uses the one unit of slack at f. Its remainder
# is ON f, hence its stretched coefficients equal those of a rank-seven
# LR triple, not a purported off-wall factorization.
def mask(a): return sum(1<<int(i) for i in np.flatnonzero(a))
x,y=np.array(V).T
hp=set()
for k in range(9):
    for v in (x,y,x+y): hp.add(tuple(np.minimum(0,v-k)))
for a,b in V:
    for s in (-1,1): hp.add(tuple(np.minimum(np.minimum(0,s*(x-a)),s*(b-y))))
el={}
for h in sorted(hp):
    h=np.array(h,dtype=np.int16); z=R@h
    assert min(z)>=0
    if not any(z): continue
    a=D@h
    g=a[:,:-1]-a[:,1:]
    assert np.all((g==0)|(g==1))
    el[tuple(z)]=(sum(mask(gg)<<(7*s) for s,gg in enumerate(g)),h)
Z=np.array(sorted(el),dtype=np.int16)
req=np.array([el[tuple(z)][0] for z in Z],dtype=np.int32)
Q=np.array([el[tuple(z)][1] for z in Z],dtype=np.int16)
need=Q@H.T; assert need.min()>=0 and len(Z)==63
cost=[sum(not(m&((1<<j)-(1<<i))) for i,j in combinations(range(8),2)) for m in range(128)]
T=np.array([a|(b<<7)|(c<<14) for a in range(128) if cost[a]<=9
            for b in range(128) if cost[b]<=9 and cost[a]+cost[b]<=13
            for c in range(128) if cost[c]<=9 and cost[a]+cost[b]+cost[c]<=13],dtype=np.int32)
assert len(T)==638871
top=((T&129)==0)
assert top.sum()==108269
allow=np.zeros((3,128),dtype=np.uint64)
for s in range(3):
    for m in range(128): allow[s,m]=mask((((req>>(7*s))&127)&~m)==0)

# Auxiliary hives A are subtracted only at an infinitesimal rational
# scale. Impose zero on every potentially tight residual facet and only
# allow gaps still guaranteed positive after B. For fixed boundary the
# sum of ALL such A has all their positive rhombi simultaneously. The
# kernel of the other rhombi gives actual two-sided rational directions.
# Count integer hives from dimension using Fulton and coefficient two;
# report separately the extra step using the reported rank-seven result.
src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <numeric>
#include <unordered_map>
using U=uint64_t;
struct Key{U a;unsigned b;bool operator==(const Key& k)const{return a==k.a&&b==k.b;}};
struct Hash{size_t operator()(Key k)const{return k.a^(U(k.b)*0x9e3779b97f4a7c15ull);}};
static U pos[63]; static unsigned poshi[63]; static int mat[84][21];
static std::unordered_map<Key,unsigned char,Hash> dims;
static long long overflow_count=0;
extern "C" void init(const short*z,const short*r){
 for(int i=0;i<63;i++)for(int j=0;j<84;j++)if(z[84*i+j]>0){
    if(j<64)pos[i]|=U(1)<<j;else poshi[i]|=1u<<(j-64);
 }
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)mat[i][j]=r[21*i+j];
}
static int dim(U v){
 U a=0;unsigned b=0;
 while(v){int i=__builtin_ctzll(v);a|=pos[i];b|=poshi[i];v&=v-1;}
 Key key{a,b};auto it=dims.find(key);if(it!=dims.end())return it->second;
 int n=0; long long m[84][21];
 for(int i=0;i<84;i++)if(i<64?!((a>>i)&1):!((b>>(i-64))&1)){
    for(int j=0;j<21;j++)m[n][j]=mat[i][j];++n;
 }
 int t=0;
 for(int j=0;j<21;j++){
    int p=t;while(p<n&&!m[p][j])++p;if(p==n)continue;
    if(p!=t)for(int k=j;k<21;k++)std::swap(m[p][k],m[t][k]);
    for(int i=t+1;i<n;i++)if(m[i][j]){
       long long A=m[t][j],B=m[i][j],g=std::gcd(A,B);A/=g;B/=g;g=0;
       for(int k=j;k<21;k++){
          __int128 x=(__int128)A*m[i][k]-(__int128)B*m[t][k];
          if(x<-( (__int128)1<<55)||x>((__int128)1<<55)){
             ++overflow_count;return 0;
          }
          m[i][k]=(long long)x;g=std::gcd(g,m[i][k]);
       }
       if(g>1)for(int k=j+1;k<21;k++)m[i][k]/=g;
    }
    ++t;
 }
 int d=std::min(3,21-t);dims[key]=(unsigned char)d;return d;
}
extern "C" void run(int n,const int*T,const U*allow,int g,U aux,unsigned char*out){
 for(int i=0;i<n;i++){
   if(out[i]==4 || (T[i]&g)!=g)continue;
   int t=T[i]^g;
   U u=aux&allow[t&127]&allow[128+((t>>7)&127)]&allow[256+(t>>14)];
   out[i]=std::max<int>(out[i],1+dim(u));
 }
}
extern "C" long long stat(int i){return i?overflow_count:(long long)dims.size();}
'''
def ptr(a):
    assert a.flags.c_contiguous
    return a.ctypes.data
with tempfile.TemporaryDirectory() as td:
    path=Path(td); (path/"faces.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                    str(path/"faces.cc"),"-o",str(path/"faces.so")],check=True)
    lib=C.CDLL(str(path/"faces.so"))
    lib.init.argtypes=[C.c_void_p]*2
    lib.run.argtypes=[C.c_int,C.c_void_p,C.c_void_p,C.c_int,C.c_uint64,C.c_void_p]
    lib.stat.argtypes=[C.c_int];lib.stat.restype=C.c_longlong
    r=np.ascontiguousarray(R[:,inner])
    lib.init(ptr(Z),ptr(r))
    digest=hashlib.sha256()
    for e,m in ((1,2),(2,3),(2,5),(3,5)):
        if time.monotonic()-start>235: break
        counts=[]; counts_no7=[]; maxes=[]
        for f,S in zip(fs,puzzles):
            fi=F.index(f)
            margin=np.where(end,e,m); margin[fi]=1
            L=np.zeros((7,len(T)),dtype=np.uint8)
            for i in range(len(Z)):
                if need[i,fi]!=1 or np.any(need[i]>margin): continue
                # For auxiliary A: all residual constants with zero
                # guaranteed margin must vanish, including f itself.
                tight=need[i]==margin
                u=mask(need[:,tight].max(axis=1)==0)
                hit=np.flatnonzero(Z[i,S])
                assert len(hit)==1 and Z[i,S[hit[0]]]==1
                lib.run(len(T),ptr(T),ptr(allow),int(req[i]),u,ptr(L[hit[0]]))
            g=np.minimum(4,L.sum(axis=0)).astype(np.uint8)
            no7=np.minimum(4,np.minimum(L,3).sum(axis=0))
            dom=top if f==fs[0] else np.ones(len(T),dtype=bool)
            counts.append(int(np.count_nonzero(dom&(g==4))))
            counts_no7.append(int(np.count_nonzero(dom&(no7==4))))
            maxes.append(np.bincount(g[dom],minlength=5).tolist())
            digest.update(bytes((e,m))+bytes(f)+g.tobytes())
        print("Margins other Weyl/middle",e,m,"covered (on-wall rank-seven result):",counts,
              "without that result:",counts_no7,"elapsed",round(time.monotonic()-start,1),flush=True)
        if e==2 and m==5: print("Single-isolated-facet histograms for certified counts 0,1,2,3,>=4:",maxes)
    print("Different exact kernel matrices",lib.stat(0),"overflow fallbacks",lib.stat(1),
          "projection digest",digest.hexdigest(),"seconds",round(time.monotonic()-start,1))
```
