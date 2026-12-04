```python
import os
for v in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np, ctypes as ct, shutil, subprocess, tempfile, time, base64, zlib
from pathlib import Path
from itertools import combinations
from math import comb

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <cstdio>
using namespace std;
using P=array<int,8>;
using U=uint64_t;
struct Len {int a,b,c;};
static int ds[]={3,6,9,18};
static int lb[19][8][8], pos[8],ok2[8],ok3[8];
static array<U,35> masks[2187];
static int mod18[512];
static unsigned rot(unsigned a,int s,int d){return ((a<<s)|(a>>(d-s)))&((1u<<d)-1);}
extern "C" int init(int *o){
    for(int s=0;s<512;s++)mod18[s]=s%18;
    pos[0]=0;pos[1]=1;for(int j=2;j<8;j++)pos[j]=3*pos[j-1];
    for(int a=0;a<2187;a++)for(int t=0;t<2187;t++){
        int z=t,b=a,s=0;
        while(b&&z){s+=(b%3)*(z%3);b/=3;z/=3;}
        if(s%3==0)masks[a][t/64]|=U(1)<<(t%64);
    }
    for(int d:ds)for(int c=1;c<=7;c++)for(int k=0;k<=c;k++)lb[d][c][k]=d;
    vector<array<unsigned,8>> rows[8];
    for(unsigned m=1;m<(1u<<18);m++){
        int c=__builtin_popcount(m);
        if(c>7)continue;
        for(int d:ds){
            unsigned r[8]={1};int n=0;
            for(int x=0;x<18;x++)if(m>>x&1){
                for(int k=++n;k;k--)r[k]|=rot(r[k-1],x%d,d);
            }
            for(int k=0;k<=c;k++)lb[d][c][k]=min(lb[d][c][k],__builtin_popcount(r[k]));
            if(d==3){
                array<unsigned,8> e{};
                for(int b=0;b<3;b++) for(int k=0;k<=c;k++)if(r[k]>>(k*b%3)&1)e[b]|=1u<<k;
                rows[c].push_back(e);
            }
        }
    }
    for(int c=1;c<=7;c++){
        ok2[c]=(1<<(c+(c%2)))-1;
        int best=-1;
        for(int pat=1;pat<(2<<c);pat+=2){
            int score=0;
            for(int k=1;k<=c;k++)if(pat>>k&1)score+=(k<c?20-abs(2*k-c):1);
            if(score<=best)continue;
            bool valid=true;
            for(const auto&e:rows[c])if(((e[0]&pat)!=pat)&&((e[1]&pat)!=pat)&&((e[2]&pat)!=pat)){valid=false;break;}
            if(valid){best=score;ok3[c]=pat;}
        }
        o[c-1]=ok3[c];
    }
    return 0;
}
struct Half {int code,l,s,l3,l6,l9,l18,a2,a3,bad;};
static void half(const uint8_t*h,const uint8_t*c,int j,int end,Half q,vector<Half>*out,bool last){
    if(j==end){if(last)out[q.l*18+mod18[q.s]].push_back(q);else out[0].push_back(q);return;}
    for(int k=0;k<=c[j] && k+q.l<=18;k++)if(ok2[c[j]]>>k&1){
        Half n=q;n.l+=k;n.s+=k*h[j];
        n.l3+=lb[3][c[j]][k]-1;n.l6+=lb[6][c[j]][k]-1;
        n.l9+=lb[9][c[j]][k]-1;n.l18+=lb[18][c[j]][k]-1;
        n.a2|=(k%2)<<j;n.a3+=pos[j]*(k%3);n.bad|=!(ok3[c[j]]>>k&1);
        half(h,c,j+1,end,n,out,last);
    }
}
struct Test {int p,a;};
struct Data {vector<Half> v[343];};
#include <map>
static map<int,Data> mem[2];
static void reset(){mem[0].clear();mem[1].clear();}
static Data& get(const uint8_t*h,const uint8_t*c,int side){
    int i=4*side;int key=c[i]+8*(c[i+1]+8*(c[i+2]+8*c[i+3]));
    auto pr=mem[side].try_emplace(key);
    if(pr.second)half(h,c,i,i+4,{},pr.first->second.v,side);
    return pr.first->second;
}
static U ortho[256][2];
static bool elim(const uint8_t*h,const uint8_t*c){
    const auto& A=get(h,c,0).v[0];auto* B=get(h,c,1).v;
    vector<Test> nonfree;
    U left[2]={~U(0),~U(0)};
    for(const Half& a:A){
        int idx=(18-a.l)*18+mod18[18-mod18[a.s]];
        for(const Half& b:B[idx]){
            if(a.l6+b.l6<5||a.l9+b.l9<8||a.l18+b.l18<17)continue;
            int p=(a.a2|b.a2)>>1;
            int u=a.a3+b.a3;
            bool f=a.l3+b.l3>=2;
            if(!f && (a.bad||b.bad))continue;
            if(f || !u){
                left[0]&=~ortho[p][0];left[1]&=~ortho[p][1];
                if(!(left[0]|left[1]))return true;
            }else if((left[0]&ortho[p][0])||(left[1]&ortho[p][1])){
                nonfree.push_back({p,u});
            }
        }
    }
    for(int t=0;t<128;t++)if(left[t/64]>>(t%64)&1){
        array<U,35> miss;miss.fill(~U(0));miss.back()=(U(1)<<(2187%64))-1;
        bool solved=false;
        for(auto q:nonfree)if(!__builtin_parity(q.p&t)){
            const auto& b=masks[q.a];U any=0;
            for(int j=0;j<35;j++)any|=(miss[j]&=~b[j]);
            if(!any){solved=true;break;}
        }
        if(!solved)return false;
    }
    return true;
}
extern "C" void run(int n,const uint8_t*h,const uint8_t*c,uint8_t* keep){
    reset();
    for(int p=0;p<128;p++)for(int t=0;t<128;t++)if(!__builtin_parity(p&t))ortho[p][t/64]|=U(1)<<(t%64);
    for(int i=0;i<n;i++)keep[i]=!elim(h,c+8*i);
    reset();
}
'''
tmp=tempfile.TemporaryDirectory()
root=Path(tmp.name)
(root/"r.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",str(root/"r.cpp"),"-o",str(root/"r.so")],check=True)
lib=ct.CDLL(str(root/"r.so"))
p8=np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS")
lib.run.argtypes=[ct.c_int,p8,p8,p8]
lib.run.restype=None
pats=np.zeros(7,np.int32)
assert lib.init(ct.c_void_p(pats.ctypes.data))==0
print("Simultaneously certified mod-3 lengths by row size:",
      [[k for k in range(c+1) if p>>k&1] for c,p in enumerate(pats,1)],flush=True)
aff=[(a,b) for a in (1,5,7,11,13,17) for b in range(18)]
seen=set(); reps=[]
for h in combinations(range(18),8):
    if h not in seen:
        reps.append(h)
        seen.update(tuple(sorted((a*y+b)%18 for y in h)) for a,b in aff)
def w(s):
    return 108*(s%18==0)-36*(s%9==0)-24*(s%6==0)+8*(s%3==0)-3*(s%2==0)+1
W=np.array([[w(s+t) for t in range(18)] for s in range(18)],float)
assert comb(37,18)*abs(W).max()<2**53
sizes=(np.indices((7,)*4).reshape(4,-1).T+1).astype(np.uint8)
gr={i:np.flatnonzero(sizes.sum(axis=1)==i) for i in range(4,29)}
place=np.array([8**i for i in range(8)],np.int32)
def half(h):
    d=np.zeros((1,19,18));d[0,0,0]=1
    for y in h:
        nxt=np.empty((len(d),7,19,18))
        for m in range(7):
            d[:,1:]+=np.roll(d[:,:-1],y,axis=2)
            nxt[:,m]=d
        d=nxt.reshape(-1,19,18)
    return d
def negative(h,L):
    perms=[tuple(h.index(z) for z in img) for a,b in aff if (a,b)!=(1,0)
           for img in [tuple((a*y+b)%18 for y in h)] if set(img)==set(h)]
    R=half(h[4:]);cs=[]
    for l in range(9,29):
        r=37-l;il,ir=gr[l],gr[r]
        lo,hi=max(0,18-r),min(l,18)
        A=L[il,lo:hi+1].reshape(len(il),-1)
        B=np.ascontiguousarray(R[ir,18-hi:19-lo][:,::-1]).reshape(len(ir),-1)
        a,b=np.nonzero((A@B.T)<=0)
        if len(a):
            c=np.column_stack((sizes[il[a]],sizes[ir[b]]))
            if perms:
                key=c@place
                keep=np.ones(len(c),bool)
                for p in perms:keep&=key<=c[:,p]@place
                c=c[keep]
            cs.append(c)
    return np.vstack(cs) if cs else np.empty((0,8),np.uint8)
old=None; counts=np.zeros((3,2),np.int64);live=[]
start=time.monotonic()
for i,h in enumerate(reps):
    if h[:4]!=old:
        old=h[:4];L=half(old)@W
    c=negative(h,L)
    keep=np.empty(len(c),np.uint8)
    lib.run(len(c),np.array(h,np.uint8),c,keep)
    idx=np.flatnonzero(keep)
    cap=c.max(axis=1)
    for j in range(3):counts[j]+=(np.sum(cap==j+5),np.sum(cap[idx]==j+5))
    live.extend((i,int(v)) for v in c[idx]@place)
    if i in (0,9,49,99,199,299,399) or time.monotonic()-start>242:
        print("supports",i+1,"counts",counts.tolist(),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>242:break
print("Final supports",i+1,"of",len(reps),"nonpositive / joint-label survivors",counts.tolist(),flush=True)
raw=b"".join(((i<<24)|v).to_bytes(5,"little") for i,v in live)
enc=base64.b85encode(zlib.compress(raw,9)).decode()
print("Live",len(live),"compressed length",len(enc))
if len(enc)<=18000:print("ALL_B85",enc)
else:print("first",live[:15])
tmp.cleanup()
```
