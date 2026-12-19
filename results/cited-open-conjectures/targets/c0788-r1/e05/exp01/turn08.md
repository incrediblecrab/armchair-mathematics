```python
import ctypes as ct
import itertools as it
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from collections import Counter
import numpy as np

start=time.monotonic()
V=np.arange(65536,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
add=np.array([[(i+j)%4+4*((i//4+j//4)%4) for j in range(16)] for i in range(16)],dtype=np.uint16)
T=np.zeros((16,65536),dtype=np.uint16)
S=np.zeros((65536,17),dtype=np.uint16)
S[:,0]=1
for i in range(16):
    p=1<<i
    T[:,p:2*p]=T[:,:p]|(np.uint16(1)<<add[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|T[i,S[:p,:-1]]
stab=np.sum((T==V)*((1<<np.arange(16,dtype=np.uint32))[:,None]),axis=0).astype(np.uint16)
canon=T.min(axis=0)
classes=[V[(pc==k)&(canon==V)].astype(np.uint16) for k in range(9)]
cl=np.concatenate(classes)
offs=np.cumsum([0]+list(map(len,classes)),dtype=np.int32)
H=[1,5,15,0x0505,0x0f0f]
Q=np.array([16//h.bit_count() for h in H])
allH=[h for h in range(1,65535,2) if stab[h]==h and pc[h] in (1,2,4,8)]
assert len(allH)==14
fills={}
Kcost=np.zeros((65536,16),dtype=np.uint8)
thr=np.zeros(16,dtype=np.uint8)
for l,h in enumerate(allH):
    im=np.bitwise_or.reduce(T[[b for b in range(16) if h>>b&1]],axis=0)
    thr[l]=16//h.bit_count()-1
    # If a summand has a period outside H modulo H, the final
    # sumset cannot have exact stabilizer H, regardless of other summands.
    Kcost[:,l]=np.where(stab[im]==h,pc[im]//h.bit_count()-1,thr[l])
    if h in H:fills[h]=im
O=np.zeros((9,9,5),dtype=np.int16)
z=np.zeros((9,9),dtype=bool)
hist=np.zeros((5,9,9,16),dtype=np.float64)
for l,h in enumerate(H):
    for k in range(1,9):
        for j in range(k+1):
            col=S[classes[k],j]
            im=fills[h][col]
            d=pc[im]//h.bit_count()-1
            O[k,j,l]=d.min()
            hist[l,k,j]=np.bincount(d[stab[im]==h],minlength=16)
            if j%4==0:z[k,j]=np.all(col&1)
def maskmap(perm):
    v=np.zeros(65536,dtype=np.uint16)
    for i,b in enumerate(perm):
        p=1<<i
        v[p:2*p]=v[:p]|(1<<int(b))
    return v
autos=[]
groups={h:[] for h in H}
for a,b,c,d in it.product(range(4),repeat=4):
    if (a*d-b*c)%2:
        f=maskmap([((a*(i%4)+b*(i//4))%4)+4*((c*(i%4)+d*(i//4))%4) for i in range(16)])
        for h in H:
            if f[h]==h:groups[h].append(len(autos))
        autos.append(canon[f])
autos=np.stack(autos)
groups={h:np.array(u,dtype=np.uint8) for h,u in groups.items()}
neg=[(-(i%4))%4+4*((-(i//4))%4) for i in range(16)]
negmask=maskmap(neg)
allow=np.zeros((16,65536),dtype=np.uint8)
for b in range(16):
    for v,p in enumerate((0,2,8,10)):
        allow[b]|=((V&(1<<neg[add[b,p]]))==0).astype(np.uint8)<<v

maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3 for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
P=np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p=1<<i
    P[:,p:2*p]=P[:,:p]|(1<<maps[:,i:i+1])
@lru_cache(None)
def orientations(groupsizes):
    out=[]
    def visit(k,free,sg,seq):
        if k==len(groupsizes):
            out.append(seq);return
        seen=set()
        for I in it.combinations([i for i in range(9) if free>>i&1],groupsizes[k]):
            h=sum(1<<i for i in I)
            if h in seen:continue
            im=P[sg,h]
            seen.update(im.tolist())
            visit(k+1,free^h,sg[im==h],seq+I)
    visit(0,511,np.arange(432),())
    return np.array(out,dtype=np.int16)
def parts(left,top,m):
    if not m:
        if not left:yield ()
        return
    for k in range(min(top,left-m+1),(left+m-1)//m-1,-1):
        for r in parts(left-k,k,m-1):yield (k,)+r
@lru_cache(None)
def compositions(m):
    return np.array([tuple(y-x-1 for x,y in zip((-1,)+c,c+(12+m-1,)))
                     for c in it.combinations(range(12+m-1),m-1)],dtype=np.int16)
def bounds(s,J,mx):
    ans=np.zeros(len(J))
    for a,q in enumerate(Q):
        I=np.flatnonzero(mx>=q)
        if not len(I):continue
        B=np.zeros((len(I),q-1));B[:,0]=1
        for i,k in enumerate(s):
            f=hist[a,k,J[I,i],:q-1]
            Y=B*f[:,0,None]
            for t in range(1,q-1):
                if f[:,t].any():Y[:,t:]+=B[:,:-t]*f[:,t,None]
            B=Y
        ans[I]+=B.sum(axis=1)
    return ans

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <chrono>
#include <emmintrin.h>
#include <cstdint>
using namespace std;
using U=uint16_t;using B=unsigned char;using X=__m128i;
using Clock=chrono::steady_clock;
static const U *T,*S,*st,*au,*ng,*cl;
static const B *al,*kc;
static const int *off;
static X th;
static inline X readx(const B*p){return _mm_loadu_si128((const X*)p);}
static inline X cost(U a){return readx(kc+16u*a);}
static inline bool zero(X a){return _mm_movemask_epi8(_mm_cmpeq_epi8(a,_mm_setzero_si128()))==65535;}
extern "C" void init(const U*t,const U*s,const U*stab,const U*aut,const U*neg,const U*c,
                     const int*o,const B*allow,const B*K,const B*threshold){
 T=t;S=s;st=stab;au=aut;ng=neg;cl=c;off=o;al=allow;kc=K;th=readx(threshold);
}
static U plusset(U a,U b){
 if(a==65535 || b==65535)return 65535;
 if(__builtin_popcount(a)>__builtin_popcount(b))swap(a,b);
 U c=0;
 while(a && c!=65535){int i=__builtin_ctz(a);a&=a-1;c|=T[65536*i+b];}
 return c;
}
struct Pat{array<B,9> j{};int key=0,odd=0,hi=0;bool neg=false;};
struct D{int c;U a,im;};
static int m,sel[9],shiftv[9],idx[9],mini[10],nc;
static vector<D> dom[9];
static vector<Pat> pats;
static int cuts[16];
static X mn[9][13],mx[9][13],pref[10][16];
static long long *N;
static Clock::time_point deadline;

static void patterns(int mm,int n,const B*js){
 m=mm;pats.assign(n,Pat{});
 for(int k=0;k<n;k++){
  auto &p=pats[k];int a=0,b=0;
  for(int i=0;i<m;i++){
   int j=p.j[i]=js[k*m+i];
   if(i){a|=(j&3)<<(2*i-2);b|=((-j)&3)<<(2*i-2);}
  }
  p.neg=b<a;p.key=min(a,b);
  for(int i=1;i<m;i++){
   int j=(p.key>>(2*i-2))&3;
   p.odd|=(j&1)<<(i-1);p.hi|=(j>>1)<<(i-1);
  }
 }
}
static bool eq(int*b,int v){
 while(v>1){
  int i=31-__builtin_clz((unsigned)v);
  if(!b[i]){b[i]=v;return true;}v^=b[i];
 }
 return !v;
}
// Enumerate the XOR masks exactly. One- and two-value domains are affine;
// three-value domains are checked separately on solutions to the linear part.
template<class Callback> static bool solve(const B*targets,Callback cb){
 const int d=m-1,nb=1<<d;
 int base[18]={};vector<int> extra;
 for(int t=0;t<nb;t++){
  int f=targets[t];if(!f)return false;if(f==15)continue;
  if(__builtin_popcount((unsigned)f)==3){extra.push_back(t);continue;}
  for(int c=1;c<4;c++){
   int p=-1;bool fixed=true;
   for(int v=0;v<4;v++)if(f&(1<<v)){
    int b=__builtin_parity((unsigned)(v&c));
    if(p<0)p=b;else if(b!=p)fixed=false;
   }
   if(fixed){
    int lhs=((c&1)?t:0)|((c&2)?(t<<d):0);
    if(!eq(base,(lhs<<1)|p))return false;
   }
  }
 }
 auto dfs=[&](auto&&self,int i,int x)->bool{
  if(i==2*d){
   int a=x&(nb-1),b=x>>d;
   for(int t:extra){
    int v=__builtin_parity((unsigned)(t&a))+2*__builtin_parity((unsigned)(t&b));
    if(!(targets[t]&(1<<v)))return false;
   }
   return cb(a,b);
  }
  int e=base[i+1];
  if(e){
   int b=(e&1)^__builtin_parity((unsigned)((e>>1)&x));
   return self(self,i+1,x|(b<<i));
  }
  return self(self,i+1,x)||self(self,i+1,x|(1<<i));
 };
 return dfs(dfs,0,0);
}
struct Con{int odd,hi;U f;};
static U merged[65536];static int stamps[65536],stamp=0;
static bool leaf(){
 ++N[1];
 vector<U> sums;sums.reserve(pats.size());
 for(auto&p:pats){
  U x=1;
  for(int i=0;i<m && x!=65535;i++)x=plusset(x,S[17*sel[i]+p.j[i]]);
  if(x==65535)return false;
  sums.push_back(p.neg?ng[x]:x);
 }
 ++N[2];++stamp;
 vector<int> reps;
 for(int k=0;k<(int)pats.size();k++){
  auto&p=pats[k];int key=p.key;
  if(stamps[key]!=stamp){stamps[key]=stamp;merged[key]=0;reps.push_back(k);}
  U f=(merged[key]|=sums[k]);
  U image=!key?1:(!p.odd?0x0505:65535);
  if((f&image)==image)return false;
 }
 ++N[3];
 vector<Con> cons;B lo[256];int nb=1<<(m-1);fill(lo,lo+nb,15);lo[0]=1;
 for(int k:reps){
  auto&p=pats[k];U f=merged[p.key];int a=0;
  for(int b=0;b<4;b++)if(al[65536*((b&1)+4*(b>>1))+f])a|=1<<b;
  if(!(lo[p.odd]&=a))return false;
  cons.push_back({p.odd,p.hi,f});
 }
 sort(cons.begin(),cons.end(),[](auto&a,auto&b){return __builtin_popcount(a.f)>__builtin_popcount(b.f);});
 return solve(lo,[&](int x,int y){
  B hi[256];fill(hi,hi+nb,15);hi[0]=1;
  for(auto &c:cons){
   int a=(__builtin_popcount((unsigned)(c.odd&x))+2*__builtin_parity((unsigned)(c.hi&x)))&3;
   int b=(__builtin_popcount((unsigned)(c.odd&y))+2*__builtin_parity((unsigned)(c.hi&y)))&3;
   if(!(hi[c.odd]&=al[65536*(a+4*b)+c.f]))return false;
  }
  ++N[4];
  return solve(hi,[&](int vx,int vy){
   shiftv[0]=0;
   for(int i=1;i<m;i++){
    int t=i-1;shiftv[i]=((x>>t)&1)+2*((vx>>t)&1)+4*((y>>t)&1)+8*((vy>>t)&1);
   }
   return true;
  });
 });
}
static int dfs(int d,int budget,U im,int h,const B*sg,int ns){
 if((++N[5]&16383)==0 && Clock::now()>deadline)return -1;
 if(d==m)return leaf();
 int i=idx[d];
 for(auto &o:dom[i]){
  if(o.c+mini[d+1]>budget)break;
  U v=plusset(im,o.im);if(st[v]!=h)continue;
  B next[96];int nn=0;
  if(ns>1){
   bool minimal=true;
   for(int k=0;k<ns;k++){
    U a=au[65536*sg[k]+o.a];
    if(a<o.a){minimal=false;break;}
    if(a==o.a)next[nn++]=sg[k];
   }
   if(!minimal)continue;
  }
  bool ok=true;
  for(int a=0;a<nc;a++){
   int j=pats[cuts[a]].j[i];
   X delta=_mm_sub_epi8(cost(S[17*o.a+j]),mn[i][j]);
   X w=pref[d+1][a]=_mm_subs_epu8(pref[d][a],delta);
   if(zero(w)){ok=false;break;}
  }
  if(!ok)continue;
  sel[i]=o.a;
  int r=dfs(d+1,budget-o.c,v,h,ns>1?next:sg,ns>1?nn:ns);
  if(r)return r;
 }
 return 0;
}
extern "C" int run(int mm,int n,const B*js,const int*s,const int*anchor,int h,const U*fillh,
                     const B*sg,int ns,long long*nn,int*answer,int millis){
 N=nn;patterns(mm,n,js);int budget=16/__builtin_popcount((unsigned)h)-2;
 deadline=Clock::now()+chrono::milliseconds(millis);
 int summin=0,mc[9];
 for(int i=0;i<m;i++){
  idx[i]=i;dom[i].clear();
  for(int k=off[s[i]];k<off[s[i]+1];k++){
   U a=cl[k],im=fillh[S[17*a+anchor[i]]];
   if(st[im]!=h)continue;
   int c=__builtin_popcount(im)/__builtin_popcount((unsigned)h)-1;
   if(c<=budget)dom[i].push_back({c,a,im});
  }
  if(dom[i].empty())return 0;
  sort(dom[i].begin(),dom[i].end(),[](auto&a,auto&b){return a.c<b.c;});
  summin+=mc[i]=dom[i][0].c;
 }
 if(summin>budget)return 0;
 ++N[0];
 for(int i=0;i<m;i++){
  while(dom[i].back().c>budget-summin+mc[i])dom[i].pop_back();
  for(int j=0;j<=s[i];j++){
   X l=_mm_set1_epi8(-1),u=_mm_setzero_si128();
   for(auto&o:dom[i]){
    X c=cost(S[17*o.a+j]);l=_mm_min_epu8(l,c);u=_mm_max_epu8(u,c);
   }
   mn[i][j]=l;mx[i][j]=u;
  }
 }
 vector<pair<int,int>> keys;
 for(int k=0;k<n;k++){
  X l=th,u=th;
  for(int i=0;i<m;i++){
   int j=pats[k].j[i];l=_mm_subs_epu8(l,mn[i][j]);u=_mm_subs_epu8(u,mx[i][j]);
  }
  if(zero(l))return 0;
  if(!zero(u))continue;
  B v[16];_mm_storeu_si128((X*)v,l);
  int score=0;for(int a:v)score+=a+(a!=0)*8;
  keys.push_back({score,k});
 }
 nc=min((int)keys.size(),16);
 partial_sort(keys.begin(),keys.begin()+nc,keys.end());
 for(int a=0;a<nc;a++){
  int k=cuts[a]=keys[a].second;X l=th;
  for(int i=0;i<m;i++)l=_mm_subs_epu8(l,mn[i][pats[k].j[i]]);
  pref[0][a]=l;
 }
 sort(idx,idx+m,[](int i,int j){return dom[i].size()<dom[j].size();});
 mini[m]=0;for(int d=m-1;d>=0;d--)mini[d]=mini[d+1]+mc[idx[d]];
 int r=dfs(0,budget,h,h,sg,ns);
 if(r==1)for(int i=0;i<m;i++){answer[2*i]=sel[i];answer[2*i+1]=shiftv[i];}
 return r;
}
extern "C" int control(int mm,int n,const B*js,const int*a,long long*nn,int*answer){
 patterns(mm,n,js);N=nn;
 for(int i=0;i<m;i++)sel[i]=a[i];
 if(!leaf())return 0;
 for(int i=0;i<m;i++){answer[2*i]=sel[i];answer[2*i+1]=shiftv[i];}
 return 1;
}
'''
def dp(r,ans):
    A=[]
    for i,a,t in zip(r,ans[::2],ans[1::2]):
        for b in range(16):
            if (int(T[t,a])>>b)&1:
                A.append(((4*(int(i)%3)+9*(b%4))%12,(4*(int(i)//3)+9*(b//4))%12))
    assert len(set(A))==len(A)
    D=np.zeros((13,12,12),dtype=np.int64);D[0,0,0]=1
    for x,y in A:
        for j in range(12,0,-1):D[j]+=np.roll(D[j-1],(x,y),(0,1))
    return A,int(D[12,0,0])

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"calc.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"calc.cpp"),"-o",str(path/"calc.so")],check=True)
    lib=ct.CDLL(str(path/"calc.so"));p=ct.c_void_p;i=ct.c_int
    lib.init.argtypes=[p]*10;lib.init.restype=None
    lib.run.argtypes=[i,i,p,p,p,i,p,p,i,p,p,i];lib.run.restype=i
    lib.control.argtypes=[i,i,p,p,p,p];lib.control.restype=i
    lib.init(*[a.ctypes.data for a in (T,S,stab,autos,negmask,cl,offs,allow,Kcost,thr)])
    r=np.arange(6,dtype=np.int16);J=compositions(6)
    js=np.ascontiguousarray(J[np.all(J<=4,axis=1)&((J@(r%3))%3==0)&((J@(r//3))%3==0)],dtype=np.uint8)
    a=np.full(6,15,dtype=np.int32);n=np.zeros(6,dtype=np.int64);ans=np.zeros(12,dtype=np.int32)
    assert lib.control(6,len(js),js.ctypes.data,a.ctypes.data,n.ctypes.data,ans.ctypes.data)==1
    A,v=dp(r,ans);assert len(A)==24 and v==0
    print("positive placement control: 24 points, direct D12(0) =",v,flush=True)

    stats=Counter();left=Counter()
    for m in (5,6,7,8,9):
        if time.monotonic()-start>232:break
        jobs=[]
        for s in parts(25,8,m):
            L=np.array(s,dtype=np.int32)
            rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
            J=compositions(m);J=J[np.all(J<=L,axis=1)]
            C=sum(O[k,J[:,i]] for i,k in enumerate(s))
            mx=np.max(np.where(C<Q-1,Q,0),axis=1)
            fixed=np.all((J%4==0)&z[L[None,:],J],axis=1)
            valid=((rows%3 @ J.T)%3==0)&((rows//3 @ J.T)%3==0)
            use=~valid[:,(mx<=2)|fixed].any(axis=1)
            if not use.any():continue
            score=bounds(s,J,mx)
            order=np.argsort(score,kind="stable")
            for r,v in zip(rows[use],valid[use]):
                ix=order[v[order]]
                h=ix[0]
                jobs.append((float(score[h]),s,tuple(map(int,r)),np.ascontiguousarray(J[h],dtype=np.int32),
                             np.ascontiguousarray(J[ix],dtype=np.uint8),int(mx[h])))
        assert len(jobs)=={5:122,6:1472,7:4609,8:4593,9:1574}[m]
        jobs.sort(key=lambda t:t[0])
        print("support",m,"inputs",len(jobs),"anchor-bound quantiles",np.quantile([j[0] for j in jobs],[0,.5,.9,1]).tolist(),flush=True)
        for k,(score,s,r,anc,js,mx) in enumerate(jobs):
            if time.monotonic()-start>246:
                left[m,"not started"]+=len(jobs)-k
                break
            L=np.array(s,dtype=np.int32)
            out=np.zeros(6,dtype=np.int64);ans=np.zeros(2*m,dtype=np.int32)
            completed=True
            for h,q in zip(H,Q):
                if q>mx:continue
                g=groups[h]
                ret=lib.run(m,len(js),js.ctypes.data,L.ctypes.data,anc.ctypes.data,h,
                            fills[h].ctypes.data,g.ctypes.data,len(g),out.ctypes.data,ans.ctypes.data,1200)
                if ret<0:
                    left[m,"interrupted"]+=1;completed=False;break
                if ret:
                    A,v=dp(r,ans)
                    assert len(A)==25
                    print("candidate",A,"independent D12(0)",v,flush=True)
                    assert v==0
                    raise SystemExit
            if completed:
                stats[m,"completed"]+=1
                for j,b in enumerate(out):stats[m,j]+=int(b)
            if k+1 in (500,1500,3000):
                print("checkpoint",m,k+1,stats[m,"completed"],round(time.monotonic()-start,1),flush=True)
        print("completed; viable subgroup branches, symmetry/pruning leaves, leaves with no full pattern, after coefficient merge, consistent low assignments, DFS nodes:",
              m,stats[m,"completed"],[stats[m,j] for j in range(6)],"incomplete",[(t,v) for (a,t),v in left.items() if a==m],flush=True)
```
