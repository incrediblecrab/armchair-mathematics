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
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
static int lb[19][8][8], pos[]={0,1,3,9,27,81,243,729};
static int pat[]={0,3,3,7,7,31,63,63},ds[]={3,6,9,18};
static array<U,35> orth3[2187];
static array<U,2> orth2[128];
static unsigned rot(unsigned a,int s,int d){return ((a<<s)|(a>>(d-s)))&((1u<<d)-1);}
extern "C" int init(){
    for(int a=0;a<2187;a++)for(int t=0;t<2187;t++){
        int s=0;for(int x=a,y=t;x&&y;x/=3,y/=3)s+=(x%3)*(y%3);
        if(s%3==0)orth3[a][t/64]|=U(1)<<(t%64);
    }
    for(int a=0;a<128;a++)for(int t=0;t<128;t++)if(!__builtin_parity(a&t))orth2[a][t/64]|=U(1)<<(t%64);
    for(int d:ds)for(int c=1;c<=7;c++)for(int k=0;k<=c;k++)lb[d][c][k]=d;
    for(unsigned m=1;m<(1u<<18);m++){
        int c=__builtin_popcount(m);if(c>7)continue;
        for(int d:ds){
            unsigned r[8]={1};int n=0;
            for(int x=0;x<18;x++)if(m>>x&1){
                for(int k=++n;k;k--)r[k]|=rot(r[k-1],x%d,d);
            }
            for(int k=0;k<=c;k++)lb[d][c][k]=min(lb[d][c][k],__builtin_popcount(r[k]));
            if(d==3){
                bool ok=false;
                for(int b=0;b<3;b++){
                    bool good=true;
                    for(int k=0;k<=c;k++)if((pat[c]>>k&1)&&!(r[k]>>(b*k%3)&1))good=false;
                    ok|=good;
                }
                if(!ok)return -1;
            }
        }
    }
    return 0;
}
struct Half {int l,s,g6,g9,g18,p,a,bad2,bad3,partial;};
struct Data {vector<Half> v[343];};
static map<int,Data> cache[2];
static void rec(const uint8_t*h,const uint8_t*c,int j,int end,Half q,Data&out,int side){
    if(j==end){out.v[side?q.l*18+q.s%18:0].push_back(q);return;}
    for(int k=0;k<=c[j] && k+q.l<=18;k++){
        Half n=q;n.l+=k;n.s+=k*h[j];
        n.g6+=lb[6][c[j]][k]-1;n.g9+=lb[9][c[j]][k]-1;n.g18+=lb[18][c[j]][k]-1;
        n.a+=pos[j]*(k%3);n.p|=(k%2)<<j;
        if(k==c[j] && !(k%2))n.bad2|=1<<j;
        if(!(pat[c[j]]>>k&1))n.bad3|=1<<j;
        if(k && k<c[j])n.partial|=1<<j;
        rec(h,c,j+1,end,n,out,side);
    }
}
static Data& get(const uint8_t*h,const uint8_t*c,int side){
    int i=4*side;int key=c[i]+8*(c[i+1]+8*(c[i+2]+8*c[i+3]));
    auto pr=cache[side].try_emplace(key);
    if(pr.second)rec(h,c,i,i+4,{},pr.first->second,side);
    return pr.first->second;
}
struct Test {int active,bad,a;};
static bool elim(const uint8_t*h,const uint8_t*c,int& why){
    int dense=0,canPure=0;
    for(int j=0;j<8;j++)if(c[j]>=4){dense|=1<<j;if(c[j]<=6)canPure|=1<<j;}
    const auto& A=get(h,c,0).v[0];auto* B=get(h,c,1).v;
    vector<Test> tests;
    array<U,2> left={~U(0),~U(0)};
    bool universal=false;
    for(const auto& a:A){
        int idx=(18-a.l)*18+(18-a.s%18)%18;
        for(const auto& b:B[idx]){
            if(a.g9+b.g9<8||a.g18+b.g18<17)continue;
            int active=(a.partial|b.partial)&dense;
            if(!active)continue;
            universal|=active==dense;
            if((left[0]|left[1]) && a.g6+b.g6>=5 && !(a.bad2|b.bad2) && __builtin_popcount(active)>=2){
                int p=(a.p|b.p)>>1;
                left[0]&=~orth2[p][0];left[1]&=~orth2[p][1];
            }
            tests.push_back({active,a.bad3|b.bad3,a.a+b.a});
        }
    }
    // With no mod-3-pure dense rows, two partially used dense rows give all mod 3.
    if(left[0]|left[1]){why=1;return false;}
    for(int pure=canPure;pure;pure=(pure-1)&canPure){
        int mixed=dense^pure;
        if(universal && __builtin_popcount(mixed)>=2)continue;
        array<U,35> miss;miss.fill(~U(0));miss.back()=(U(1)<<(2187%64))-1;
        bool solved=false;
        for(auto q:tests){
            // A partial pure dense row supplies both lifts in C6 of the same mod-3 sum.
            if(!(q.active&pure))continue;
            if(__builtin_popcount(q.active&mixed)>=2){solved=true;break;}
            if(q.bad&~pure)continue;
            U any=0;const auto& m=orth3[q.a];
            for(int j=0;j<35;j++)any|=(miss[j]&=~m[j]);
            if(!any){solved=true;break;}
        }
        if(!solved){why=2+__builtin_popcount(mixed);return false;}
    }
    why=0;return true;
}
extern "C" void run(int n,const uint8_t*h,const uint8_t*c,uint8_t* reason){
    cache[0].clear();cache[1].clear();
    for(int i=0;i<n;i++){int why=0;elim(h,c+8*i,why);reason[i]=why;}
    cache[0].clear();cache[1].clear();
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
assert lib.init()==0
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
old=None; counts=np.zeros((3,11),np.int64);live=[]
start=time.monotonic()
for i,h in enumerate(reps):
    if h[:4]!=old:
        old=h[:4];L=half(old)@W
    c=negative(h,L)
    reason=np.empty(len(c),np.uint8)
    lib.run(len(c),np.array(h,np.uint8),c,reason)
    cap=c.max(axis=1)
    for j in range(3):counts[j]+=np.bincount(reason[cap==j+5],minlength=11)
    idx=np.flatnonzero(reason)
    live.extend((i,int(v)) for v in c[idx]@place)
    if i in (0,9,49,99,199,299,399) or time.monotonic()-start>242:
        print("supports",i+1,"still live",counts[:,1:].sum(axis=1).tolist(),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>242:break
print("Final supports",i+1,"of",len(reps),"counts by max and reason (0=excluded, 1=all mixed, 2+j=j mixed with at least one pure)",counts.tolist())
raw=b"".join(((i<<24)|v).to_bytes(5,"little") for i,v in live)
enc=base64.b85encode(zlib.compress(raw,9)).decode()
print("Live",len(live),"compressed length",len(enc))
if len(enc)<=20000:print("ALL_B85",enc)
else:
    from collections import Counter
    print("shapes",Counter(tuple(sorted((v>>(3*j))&7 for j in range(8))) for _,v in live).most_common(10))
    print("first",live[:15])
tmp.cleanup()
```
