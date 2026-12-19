```python
import ctypes as ct
import itertools as it
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
import numpy as np

# Resolve the order-two stabilizer branches left by turn 12. Project by
# H=<(2,0)>. A projected point occurs once or twice. At a fixed projected
# placement each singleton has one unknown lift bit and every double has
# both lifts. Every projected zero 12-subset gives a binary linear equation.
jobs=[
((4,4,4,4,2,2,2,2,1),(0,1,3,4,2,5,6,8,7),(1,3,1,3,1,1,1,1,0)),
((4,4,4,3,3,2,2,2,1),(0,1,3,4,5,6,7,8,2),(1,1,2,2,2,1,1,1,1)),
((4,4,4,3,2,2,2,2,2),(0,1,3,2,4,5,6,7,8),(2,2,1,2,1,1,1,1,1)),
((4,4,4,3,2,2,2,2,2),(0,1,3,4,2,5,6,7,8),(1,3,3,1,1,1,1,1,0)),
((4,4,3,3,3,2,2,2,2),(0,1,3,4,5,2,6,7,8),(1,1,2,2,2,1,1,1,1)),
((4,4,3,3,3,2,2,2,2),(0,1,3,4,6,2,5,7,8),(2,1,2,1,2,1,1,1,1)),
((4,4,3,3,3,2,2,2,2),(0,1,3,4,8,2,5,6,7),(1,2,2,1,2,1,1,1,1))]
V=np.arange(65536,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
g=np.array([[(i+j)%4+4*((i//4+j//4)%4) for j in range(16)] for i in range(16)],np.uint16)
tr=np.zeros((16,65536),np.uint16)
S=np.zeros((65536,17),np.uint16);S[:,0]=1
for i in range(16):
    p=1<<i
    tr[:,p:2*p]=tr[:,:p]|(np.uint16(1)<<g[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|tr[i,S[:p,:-1]]
rep=[(q&1)+4*(q//2) for q in range(8)]
cos=[int(tr[x,5]) for x in rep]
counts=np.stack([pc[V&c] for c in cos],axis=1).astype(np.int32)
codes=counts@(3**np.arange(8))
align=tr[np.array(rep)[codes[tr[rep]].argmin(axis=0)],V]
proj=np.sum((counts!=0)*(1<<np.arange(8)),axis=1)
full=np.sum((counts==2)*(1<<np.arange(8)),axis=1)
def qa(x,y):return ((x^y)&1)+2*((x//2+y//2)%4)
qt=np.zeros((8,256),np.uint8)
for i in range(8):
    p=1<<i
    qt[:,p:2*p]=qt[:,:p]|np.array([1<<qa(x,i) for x in range(8)],np.uint8)[:,None]
sumtab=np.zeros((256,256),np.uint8)
for i in range(8):
    p=1<<i
    sumtab[p:2*p]=sumtab[:p]|qt[i]
aper=np.all(qt[1:]!=np.arange(256),axis=0).astype(np.uint8)
neg=np.array([sum(1<<((i&1)+2*((-i//2 if i%2==0 else -(i//2))%4))
                  for i in range(8) if u>>i&1) for u in range(256)],np.uint8)
assert all(qa(i, int(neg[1<<i]).bit_length()-1)==0 for i in range(8))
@lru_cache(None)
def dom(k,j):
    I=V[(pc==k)&(tr.min(axis=0)==V)]
    I=align[I]
    out=[]
    for code in np.unique(codes[I]):
        W=I[codes[I]==code]
        U=proj[S[W,:k+1]]
        assert np.all(U==U[0])
        F=np.bitwise_and.reduce(full[S[W,:k+1]],axis=0)
        u=U[0];cost=int(u[j]).bit_count()-1
        if not aper[u[j]] or cost>6:continue
        dr=sum(1<<i for i,h in enumerate((0x0f0f,0x5555,0xa5a5))
               if np.all(((W&h)==0)|((W&h)==W)))
        out.append([cost,int(u[j]),dr,int(code)]+[int(a)+256*int(b) for a,b in zip(u,F)]+[0]*(4-k))
    return sorted(out)
def pats(s,r,anc):
    J=[]
    def rec(i,left,x,y,row):
        if i==len(s):
            if left==x%3==y%3==0:J.append(row)
            return
        for b in range(max(0,left-sum(s[i+1:])),min(left,s[i])+1):
            rec(i+1,left-b,x+b*(r[i]%3),y+b*(r[i]//3),row+(b,))
    rec(0,12,0,0,())
    assert anc in J
    J.remove(anc)
    return np.ascontiguousarray([anc]+J,dtype=np.uint8)

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <chrono>
#include <cstdint>
using namespace std;
using B=unsigned char;
static const B *st,*ap,*neg;
extern "C" void init(const B*s,const B*a,const B*n){st=s;ap=a;neg=n;}
static inline int add(int a,int b){return ((a^b)&1)+2*(((a>>1)+(b>>1))&3);}
static bool eq(int*b,int v){
 while(v>1){
  int i=31-__builtin_clz((unsigned)v);
  if(!b[i]){b[i]=v;return true;}v^=b[i];
 }return !v;
}
template<class F>static bool solve(int n,int*b,int x,int i,F &f){
 if(i==n)return f(x);
 int v=b[i+1];
 if(v)return solve(n,b,x|(((v&1)^__builtin_parity((unsigned)((v>>1)&x)))<<i),i+1,f);
 return solve(n,b,x,i+1,f)||solve(n,b,x|(1<<i),i+1,f);
}
struct P{array<B,9> j{};int key,odd,hi;bool neg,anc;};
static int m,idx[9],mn[10],sel[9],cnt[9],outer[9],answer[25],plen;
static const int *dom[9];
static vector<P> pats;
static int epoch,stamp[65536],forbid[65536];
static long long *N;
static auto deadline=chrono::steady_clock::now();
struct Pt{int i,x,y,var;};
struct Sub{int n=0,a=0,b=0,x=0,y=0,vars=0;};
static bool lift(int x,int y,int z){
 ++N[4];Pt pts[25];int n=0,nv=0;
 for(int i=0;i<m;i++){
  int code=dom[i][9*sel[i]+3];
  int b=i? ((x>>(i-1))&1)+2*((y>>(i-1))&1)+4*((z>>(i-1))&1):0;
  for(int q=0;q<8;q++,code/=3){
   int k=code%3,p=add(q,b);
   for(int a=0;a<k;a++)pts[n++]={outer[i],(p&1)+2*a,p>>1,k==1?(1<<nv):0};
   nv+=(k==1);
  }
 }
 if(n!=plen)__builtin_trap();
 static Sub L[8192],R[8192];static vector<int> buckets[13*72];
 for(auto&v:buckets)v.clear();
 int half=n/2,sz[2]={half,n-half};
 for(int h=0;h<2;h++){
  Sub*ss=h?R:L;
  for(int mask=0;mask<(1<<sz[h]);mask++){
   Sub w{};
   if(mask){
    int i=__builtin_ctz((unsigned)mask)+(h?half:0);
    Pt p=pts[i];w=ss[mask&(mask-1)];w.n++;
    w.a=(w.a+p.i%3)%3;w.b=(w.b+p.i/3)%3;
    w.x=(w.x+p.x)&3;w.y=(w.y+p.y)&3;w.vars^=p.var;
   }
   ss[mask]=w;
   if(!h && w.n<=12)buckets[72*w.n+8*(3*w.b+w.a)+2*w.y+(w.x&1)].push_back(mask);
  }
 }
 int base[27]={};
 for(int mask=0;mask<(1<<sz[1]);mask++){
  Sub v=R[mask];if(v.n>12)continue;
  int key=72*(12-v.n)+8*(3*((3-v.b)%3)+(3-v.a)%3)+2*((-v.y)&3)+(v.x&1);
  for(int j:buckets[key]){
   auto&w=L[j];int rhs=1^(((w.x+v.x)>>1)&1);
   ++N[5];if(!eq(base,((w.vars^v.vars)<<1)|rhs))return false;
  }
 }
 int w=0;
 for(int i=0;i<nv;i++)if(base[i+1])
  w|=(((base[i+1]&1)^__builtin_parity((unsigned)((base[i+1]>>1)&w)))<<i);
 for(int i=0;i<n;i++){
  auto p=pts[i];int xx=p.x+2*bool(p.var&w);
  answer[i]=((4*(p.i%3)+9*xx)%12)+12*((4*(p.i/3)+9*p.y)%12);
 }
 return true;
}
static bool leaf(){
 ++N[1];++epoch;vector<int> keys;
 for(int k=0;k<(int)pats.size();k++){
  auto&p=pats[k];int u=1,f=0;
  for(int i=0;i<m;i++){
   int a=dom[i][9*sel[i]+4+p.j[i]],v=a&255,g=a>>8;
   f=st[(f<<8)+v]|st[(u<<8)+g];u=st[(u<<8)+v];
  }
  if(p.anc)f=u;
  if(!f)continue;
  if(stamp[p.key]!=epoch){stamp[p.key]=epoch;forbid[p.key]=0;keys.push_back(k);}
  f=forbid[p.key]|=(p.neg?neg[f]:f);
  int im=!p.key?1:(!p.odd?17:255);
  if((f&im)==im)return false;
 }
 ++N[2];int d=m-1,nb=1<<d;
 int masks[256];fill(masks,masks+nb,15);masks[0]=1;
 for(int k:keys){
  auto&p=pats[k];int f=255^forbid[p.key];
  if(!(masks[p.odd]&=((f|(f>>4))&15)))return false;
 }
 int lowbase[18]={};vector<int>extra;
 for(int t=1;t<nb;t++){
  int f=masks[t];if(f==15)continue;
  if(__builtin_popcount((unsigned)f)==3){extra.push_back(t);continue;}
  for(int c=1;c<4;c++){
   int vals=0;for(int a=0;a<4;a++)if(f>>a&1)vals|=1<<__builtin_parity((unsigned)(a&c));
   int lhs=((c&1)?t:0)|((c&2)?(t<<d):0);
   if(vals!=3 && !eq(lowbase,(lhs<<1)|(vals==2)))return false;
  }
 }
 auto low=[&](int w){
  int x=w&(nb-1),y=w>>d,high[10]={};
  for(int t:extra){
   int v=__builtin_parity((unsigned)(x&t))+2*__builtin_parity((unsigned)(y&t));
   if(!(masks[t]>>v&1))return false;
  }
  for(int k:keys){
   auto&p=pats[k];
   int a=__builtin_parity((unsigned)(x&p.odd));
   int b=(-__builtin_popcount((unsigned)(y&p.odd))-2*__builtin_parity((unsigned)(y&p.hi)))&3;
   int v=a+2*b,f=255^forbid[p.key],ms=((f>>v)&1)+2*((f>>(v^4))&1);
   if(!ms || (ms!=3 && !eq(high,(p.odd<<1)|(ms==2))))return false;
  }
  ++N[3];auto highcb=[&](int z){return lift(x,y,z);};
  return solve(d,high,0,0,highcb);
 };return solve(2*d,lowbase,0,0,low);
}
extern "C" int run(int mm,int n,const B*js,const int*off,const int*data,const int*r,
 int skipPure,int points,long long*out,int*ans,int millis){
 m=mm;N=out;plen=points;deadline=chrono::steady_clock::now()+chrono::milliseconds(millis);
 pats.assign(n,P{});int freq[65536]={};
 for(int k=0;k<n;k++){
  auto&p=pats[k];int a=0,b=0;p.anc=!k;
  for(int i=0;i<m;i++){
   int j=p.j[i]=js[k*m+i];if(i){a|=(j&3)<<(2*i-2);b|=((-j)&3)<<(2*i-2);}
  }
  p.neg=b<a;p.key=min(a,b);freq[p.key]++;
  for(int i=1;i<m;i++){
   int j=(p.key>>(2*i-2))&3;p.odd|=(j&1)<<(i-1);p.hi|=(j>>1)<<(i-1);
  }
 }
 stable_sort(pats.begin(),pats.end(),[&](auto&x,auto&y){
  if(x.anc!=y.anc)return x.anc;
  if(bool(x.key)!=bool(y.key))return !x.key;
  return freq[x.key]>freq[y.key];
 });
 for(int i=0;i<m;i++){outer[i]=r[i];idx[i]=i;cnt[i]=off[i+1]-off[i];dom[i]=data+9*off[i];if(!cnt[i])return 0;}
 sort(idx,idx+m,[&](int a,int b){return cnt[a]<cnt[b];});
 mn[m]=0;for(int i=m-1;i>=0;i--)mn[i]=mn[i+1]+dom[idx[i]][0];
 auto dfs=[&](auto&&self,int d,int left,int im,int dirs)->int{
  if((++N[0]&8191)==0 && chrono::steady_clock::now()>deadline)return -1;
  if(d==m){if(skipPure && dirs){N[6]++;return 0;}return leaf();}
  int i=idx[d];
  for(int l=0;l<cnt[i];l++){
   const int*q=dom[i]+9*l;int v=left-q[0];if(v<mn[d+1])break;
   int a=st[im*256+q[1]];if(!ap[a])continue;
   sel[i]=l;int b=self(self,d+1,v,a,dirs&q[2]);if(b)return b;
  }return 0;
 };
 int result=dfs(dfs,0,6,1,7);if(result==1)copy(answer,answer+points,ans);
 return result;
}
'''
def verify(a):
    A=[(q%12,q//12) for q in map(int,a)]
    assert len(A)==len(set(A))
    D=np.zeros((13,12,12),np.int64);D[0,0,0]=1
    for x,y in A:
        for j in range(12,0,-1):D[j]+=np.roll(D[j-1],(x,y),(0,1))
    print("explicit points",A,"independent D12(0)",int(D[12,0,0]),flush=True)
    assert D[12,0,0]==0

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"f.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"f.cpp"),"-o",str(path/"f.so")],check=True)
    lib=ct.CDLL(str(path/"f.so"));p=ct.c_void_p;i=ct.c_int
    lib.init.argtypes=[p,p,p];lib.init.restype=None
    lib.run.argtypes=[i,i,p,p,p,p,i,i,p,p,i];lib.run.restype=i
    lib.init(sumtab.ctypes.data,aper.ctypes.data,neg.ctypes.data)
    for k,(s,r,anc) in enumerate(jobs,1):
        js=pats(s,r,anc);ds=[dom(a,b) for a,b in zip(s,anc)]
        off=np.cumsum([0]+list(map(len,ds)),dtype=np.int32)
        data=np.array([u for d in ds for u in d],dtype=np.int32)
        assert data.shape[1]==9
        rr=np.array(r,np.int32);out=np.zeros(7,np.int64);ans=np.zeros(25,np.int32)
        tic=time.monotonic()
        ret=lib.run(len(s),len(js),js.ctypes.data,off.ctypes.data,data.ctypes.data,rr.ctypes.data,
                    1,25,out.ctypes.data,ans.ctypes.data,28000)
        print(k,"patterns",len(js),"result (0 exhausted; -1 timeout)",ret,
              "nodes, leaves, merged survivors, low assignments, projected placements, lift equations, pure leaves:",
              out.tolist(),"seconds",round(time.monotonic()-tic,2),flush=True)
        if ret==1:
            verify(ans)
            break
```
