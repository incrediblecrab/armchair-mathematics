```python
from pathlib import Path
import pickle, shutil, subprocess, sys
from time import monotonic

work = Path("/tmp/degree8199-jtilfesd")
sys.path.insert(0, str(work))
from engine import *

# Four-list meet-in-the-middle: bucket by the first residue, join on the
# second, then check whether the next prime has any ternary extension.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
struct Digit { int x,y,u,v; };
struct Link { int u,v,code,next; };
inline int red(int a,int p){return a<0?a+p:(a>=p?a-p:a);}
static vector<Digit> block(const int *w,int start,int len,int p,int q){
    vector<Digit> a(1,Digit{0,0,0,0});
    for(int k=start;k<start+len;++k){
        int z=a.size(); a.resize(3*z);
        for(int i=0;i<z;++i){
            auto e=a[i]; const int *c=w+4*k;
            a[z+i]={red(e.x+c[0],p),red(e.y+c[1],p),red(e.u+c[2],q),red(e.v+c[3],q)};
            a[2*z+i]={red(e.x-c[0],p),red(e.y-c[1],p),red(e.u-c[2],q),red(e.v-c[3],q)};
        }
    }
    return a;
}
static void tails(const int *w,int s,int q,int u,int v,vector<uint64_t>& ok){
    if(!s){
        unsigned i=u*q+v; ok[i>>6] |= uint64_t(1)<<(i&63); return;
    }
    tails(w+4,s-1,q,u,v,ok);
    tails(w+4,s-1,q,red(u+w[2],q),red(v+w[3],q),ok);
    tails(w+4,s-1,q,red(u-w[2],q),red(v-w[3],q),ok);
}
extern "C" int solve(int p,int q,int g,int s,const int *w,
                     int tx,int ty,int tu,int tv,uint64_t *out,int cap,uint64_t *raw){
    vector<uint64_t> ok((q*q+63)/64);
    tails(w+4*g,s,q,0,0,ok);
    int h=g/2, a=h/2, c=(g-h)/2;
    auto A=block(w,0,a,p,q),B=block(w,a,h-a,p,q);
    auto C=block(w,h,c,p,q),D=block(w,h+c,g-h-c,p,q);
    vector<vector<int>> bb(p),dd(p);
    for(int j=0;j<(int)B.size();++j) bb[B[j].x].push_back(j);
    for(int j=0;j<(int)D.size();++j) dd[D[j].x].push_back(j);
    vector<int> head(p,-1); vector<Link> links;
    uint64_t factor=A.size()*uint64_t(B.size());
    int num=0; *raw=0;
    for(int t=0;t<p;++t){
        fill(head.begin(),head.end(),-1); links.clear();
        for(int i=0;i<(int)A.size();++i){
            auto e=A[i];
            for(int j:bb[red(t-e.x,p)]){
                auto f=B[j]; int y=red(e.y+f.y,p), z=links.size();
                links.push_back({red(e.u+f.u,q),red(e.v+f.v,q),
                                 i+int(A.size())*j,head[y]});
                head[y]=z;
            }
        }
        int want=red(tx-t,p);
        for(int i=0;i<(int)C.size();++i){
            auto e=C[i];
            for(int j:dd[red(want-e.x,p)]){
                auto f=D[j];
                int y=red(ty-red(e.y+f.y,p),p);
                int u=red(tu-red(e.u+f.u,q),q), v=red(tv-red(e.v+f.v,q),q);
                for(int z=head[y];z!=-1;z=links[z].next){
                    ++*raw; auto m=links[z];
                    unsigned key=red(u-m.u,q)*q+red(v-m.v,q);
                    if((ok[key>>6]>>(key&63))&1){
                        if(num==cap) return -1;
                        out[num++]=m.code+factor*(i+C.size()*uint64_t(j));
                    }
                }
            }
        }
    }
    return num;
}
'''
(work/"four.cpp").write_text(cpp)
compiler = shutil.which("g++") or shutil.which("clang++")
if not compiler:
    raise RuntimeError("No C++ compiler; use a NumPy bucket join next turn")
subprocess.run([compiler,"-std=c++17","-O3","-shared","-fPIC",
                str(work/"four.cpp"),"-o",str(work/"four.so")],check=True)

driver = r'''
from engine import *
import ctypes as ct
from pathlib import Path
work = Path(__file__).parent
lib = ct.CDLL(str(work/"four.so"))
i32=ct.c_int
u64=ct.c_uint64
ip=ct.POINTER(i32)
up=ct.POINTER(u64)
lib.solve.argtypes=[i32,i32,i32,i32,ip,i32,i32,i32,i32,up,i32,up]
lib.solve.restype=i32

def native(p,q,g,s,w,t,cap=160000):
    out=np.empty(cap,dtype=np.uint64)
    raw=u64()
    cnt=lib.solve(p,q,g,s,w.ctypes.data_as(ip),*t,out.ctypes.data_as(up),cap,ct.byref(raw))
    if cnt<0: raise StopStage("lookahead side exceeded %d outputs after %d matches"%(cap,raw.value))
    return raw.value, list(map(int,out[:cnt]))

def wide(p,q,prev,front,rules,zl,zr,deadline):
    d=n-p
    free=[k for k in range(prev+1,d+1) if not ((zl&zr)>>k)&1]
    tail=[k for k in range(d+1,n-q+1) if not ((zl&zr)>>k)&1]
    g=len(free)
    if len(tail)>15:
        q,tail=1,[]
    if g>36: raise StopStage("four-list gap exceeds 36")
    old=sorted({k for L,R in front for k in bits(L|R)})
    wp=weights(p,free)
    wq=weights(q,free+tail)
    oldp=dict(zip(old,zip(*weights(p,old))))
    oldq=dict(zip(old,zip(*weights(q,old))))
    @lru_cache(maxsize=50000)
    def val(mask):
        s=[0]*8
        for k in bits(mask):
            for i,v in enumerate(oldp[k]+oldq[k]): s[i]+=v
        return s
    def matrix(i):
        return np.ascontiguousarray(np.array([
            wp[i]+[0]*len(tail),wp[i+2]+[0]*len(tail),wq[i],wq[i+2]
        ],dtype=np.int32).T)
    mats=[matrix(0),matrix(1)]
    bases=[sum(wp[1]),sum(wp[3]),sum(wq[1]),sum(wq[3])]
    mods=(p,p,q,q)
    stat=[]
    @lru_cache(maxsize=32)
    def table(i,t):
        if monotonic()>deadline: raise StopStage("time budget, incomplete stage")
        raw,sol=native(p,q,g,len(tail),mats[i],t)
        stat.append((i,raw,len(sol)))
        if i: return [decode(code) for code in sol]
        by=defaultdict(list)
        for code in sol:
            s,pos=decode(code)
            by[s].append(pos)
        return by
    @lru_cache(maxsize=50000)
    def lift(x):return expand(x,free)
    tests=projections(rules,(1<<(d+1))-1)
    nxt=[]
    for L,R in front:
        l,r=val(L),val(R)
        yt=tuple((r[j]-l[j])%m for j,m in zip((0,2,4,6),mods))
        xt=tuple((-r[j]-l[j]-b)%m for j,m,b in zip((1,3,5,7),mods,bases))
        yy=table(0,yt)
        for sx,px in table(1,xt):
            sy=((1<<g)-1)^sx
            for py in yy.get(sy,()):
                nl=L|lift(px|py); nr=R|lift(px|(sy^py))
                if nl&zl or nr&zr: continue
                if all((nl&a,nr&b) in opts for a,b,opts in tests):
                    nxt.append((nl,nr))
                    if len(nxt)>60000: raise StopStage("wide joined frontier exceeds 60000")
    assert (0,0) in nxt
    print("wide",p,"free",g,"lookahead",q,"tail",len(tail),
          "side counts (parity,raw,extendible)",stat[:4],"joined",len(nxt),flush=True)
    return nxt

def resume(seconds):
    with open(work/'state.pkl','rb') as f: prev,front,rules,zl,zr,history=pickle.load(f)
    primes=list(reversed(list(primerange(mid+1,n+1))))
    deadline=monotonic()+seconds
    for ix,p in enumerate(primes):
        if n-p<=prev: continue
        try:
            if monotonic()>deadline: raise StopStage("time budget")
            if n-p-prev>=22 and ix+1<len(primes):
                nxt=wide(p,primes[ix+1],prev,front,rules,zl,zr,deadline)
            else:
                nxt=step(p,prev,front,rules,zl,zr,deadline=deadline)
        except StopStage as e:
            print("TRUNCATED before",p,":",e,flush=True)
            break
        prev,front=n-p,nxt
        history.append((p,prev,len(front)))
        if len(front)>1 or len(history)%50==0: print("stage",history[-1],flush=True)
        save(work,prev,front,rules,zl,zr,history)
    print("last complete",history[-1],"peak retained",max(h[2] for h in history))
    if len(front)<=4:
        print("last supports (left,reflected right)",[(list(bits(l)),list(bits(r))) for l,r in front])
'''
(work/"driver.py").write_text(driver)
from driver import native, resume
import numpy as np
from itertools import product
p,q,g,s=11,7,5,2
w=np.array([[(3*k+1)%p,(k*k+3)%p,(2*k+3)%q,(k*k+1)%q] for k in range(g+s)],dtype=np.int32)
t=(2,7,1,3)
tailset={tuple(sum(z[i]*int(w[g+i,j]) for i in range(s))%q for j in (2,3))
         for z in product((0,1,-1),repeat=s)}
want=[]; rawwant=0
for z in product((0,1,-1),repeat=g):
    v=[sum(z[i]*int(w[i,j]) for i in range(g)) for j in range(4)]
    if (v[0]%p,v[1]%p)!=t[:2]: continue
    rawwant+=1
    if ((t[2]-v[2])%q,(t[3]-v[3])%q) in tailset:
        want.append(sum((0,1,-1).index(x)*3**i for i,x in enumerate(z)))
raw,got=native(p,q,g,s,w,t)
assert raw==rawwant and sorted(got)==sorted(want)
resume(220)
```
