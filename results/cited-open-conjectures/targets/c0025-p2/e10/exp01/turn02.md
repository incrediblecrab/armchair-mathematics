```python
from pathlib import Path
from shutil import which
import subprocess, sys, time
import numpy as np

work = Path("co3_work")
work.mkdir(exist_ok=True)
model = np.load("co3-model-zxzfxr42.npz")
gens = model["gens"]
N = 495766656000
assert gens.shape[1] == 276
print("Model:", gens.shape, "compiler:", which("c++"), flush=True)

# Exact transporter for c*g=h*c in a specified permutation group.
# Random elements only populate transversal tables. Distinct normal forms
# are distinct group elements; reaching the known order certifies completeness.
src = r'''
#include <array>
#include <vector>
#include <numeric>
#include <algorithm>
#include <random>
#include <cstdint>
#include <stdexcept>
using namespace std;
constexpr int n=276;
using P=array<uint16_t,n>;
using U=uint64_t;
P id(){ P p; iota(p.begin(),p.end(),0); return p; }
P mul(const P&a,const P&b){P p;for(int j=0;j<n;j++)p[j]=a[b[j]];return p;}
P inv(const P&a){P p;for(int j=0;j<n;j++)p[a[j]]=j;return p;}
struct DS{
  array<int,n> a;
  DS(){iota(a.begin(),a.end(),0);}
  int root(int i){return a[i]==i?i:a[i]=root(a[i]);}
  void join(int i,int j){i=root(i);j=root(j);if(i!=j)a[j]=i;}
};
struct L{
  int b; array<int,n> pos,orb;
  vector<P> t,ti;
  vector<array<int,3>> checks;
  L(int v):b(v){pos.fill(-1);pos[b]=0;t.push_back(id());ti.push_back(id());}
};
struct E{
  vector<L> ls;
  P g,answer,hp[5],gp[5]; array<int,n> gl,hl;
  vector<P> cg;
  U ord;
  static array<int,n> lens(const P&p){
    array<int,n>a{};for(int i=0;i<n;i++)if(!a[i]){
      int k=1,j=p[i];while(j!=i){k++;j=p[j];}
      do{a[j]=k;j=p[j];}while(j!=i);
    }return a;
  }
  E(const P*gs,int k,U size,const P&x,const P&base):g(x),ord(size){
    vector<L> tmp;for(auto b:base)tmp.emplace_back(b);
    vector<P> pool(gs,gs+k); int np=max(30,2*k);
    while((int)pool.size()<np)pool.push_back(gs[pool.size()%k]);
    mt19937 rnd(713897); P r=id();U prod=1;
    for(int it=0;prod<size && it<160000;it++){
      int i=rnd()%np,j=rnd()%(np-1);if(j>=i)j++;
      P a=(rnd()&1)?inv(pool[j]):pool[j];
      pool[i]=(rnd()&1)?mul(pool[i],a):mul(a,pool[i]);
      r=mul(r,pool[i]); if(it<100)continue;
      P z=r;
      for(auto &l:tmp){
        int v=z[l.b];if(v==l.b)continue;
        int idx=l.pos[v];
        if(idx<0){int m=l.t.size();l.pos[v]=m;l.t.push_back(z);
          l.ti.push_back(inv(z));prod=prod/m*(m+1);break;}
        z=mul(l.ti[idx],z); if(z==id())break;
      }
    }
    if(prod!=size)throw runtime_error("incomplete chain");
    for(auto &l:tmp)if(l.t.size()>1)ls.push_back(move(l));
    gp[0]=id();for(int i=1;i<=4;i++)gp[i]=mul(g,gp[i-1]);gl=lens(g);
    DS d;
    for(int m=(int)ls.size()-1;m>=0;m--){
      auto &l=ls[m];
      for(const auto&t:l.t)for(int j=0;j<n;j++)d.join(j,t[j]);
      array<int,n> sz{};
      for(int j=0;j<n;j++){l.orb[j]=d.root(j);sz[l.orb[j]]++;}
      for(int j=0;j<n;j++)if(sz[l.orb[j]]==1)
        for(int e=1;e<=min(4,gl[j]);e++)
          l.checks.push_back({j,e,l.orb[gp[e][j]]});
      stable_sort(l.checks.begin(),l.checks.end(),
        [&](const auto&a,const auto&b){return sz[a[2]]<sz[b[2]];});
    }
  }
  void seth(const P&h){
    hp[0]=id();for(int j=1;j<=4;j++)hp[j]=mul(h,hp[j-1]);hl=lens(h);
  }
  bool dfs(int i,const P&p,const P&pi){
    if(i==(int)ls.size()){
      for(int j=0;j<n;j++)if(p[g[j]]!=hp[1][p[j]])return false;
      answer=p;return true;
    }
    auto &l=ls[i];
    for(const auto&a:l.checks)
      if(l.orb[pi[hp[a[1]][p[a[0]]]]]!=a[2])return false;
    for(int k=0;k<(int)l.t.size();k++){
      if(hl[p[l.t[k][l.b]]]!=gl[l.b])continue;
      if(k==0){if(dfs(i+1,p,pi))return true;}
      else if(dfs(i+1,mul(p,l.t[k]),mul(l.ti[k],pi)))return true;
    }return false;
  }
  U central(){
    seth(g);cg.clear();U s=1;
    for(int i=(int)ls.size()-1;i>=0;i--){
      auto &l=ls[i];DS d;
      auto add=[&](const P&a){for(int j=0;j<n;j++)d.join(j,a[j]);};
      for(const auto&a:cg)add(a);
      vector<int> ruled;
      for(int k=1;k<(int)l.t.size();k++){
        const P&t=l.t[k];int v=t[l.b];
        if(gl[v]!=gl[l.b] || d.root(l.b)==d.root(v))continue;
        bool skip=false;for(int w:ruled)if(d.root(w)==d.root(v)){skip=true;break;}
        if(skip)continue;
        if(dfs(i+1,t,l.ti[k])){cg.push_back(answer);add(answer);}
        else ruled.push_back(v);
      }
      int m=0;for(int j=0;j<n;j++)if(d.root(j)==d.root(l.b))m++;
      s*=m;
    }return s;
  }
};
extern "C" {
void* make(const P*gs,int k,U sz,const P*x,const P*b){
  try{return new E(gs,k,sz,*x,*b);}catch(const runtime_error&){return nullptr;}
}
void release(E*t){delete t;}
int conj(E*t,const P*h,P*out){t->seth(*h);if(!t->dfs(0,id(),id()))return 0;
  *out=t->answer;return 1;}
U cent(E*t){return t->central();}
int ngens(E*t){return t->cg.size();}
void copygens(E*t,P*out){copy(t->cg.begin(),t->cg.end(),out);}
}
'''
(work/"engine.cpp").write_text(src)
if not which("c++"):
    print("No native compiler; use the Python transversal fallback next.")
else:
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(work/"engine.cpp"),
                    "-o",str(work/"engine.so")], check=True)
    wrapper = r'''
from pathlib import Path
from math import lcm
import ctypes as C
import numpy as np
W=Path(__file__).resolve().parent
M=np.load(W.parent/"co3-model-zxzfxr42.npz")
GS=M["gens"]; GR=M["gram"]; NH=int(M["num_m23"]); N=495766656000
I=np.arange(276,dtype=np.uint16)
dll=C.CDLL(str(W/"engine.so"))
ptr=C.c_void_p
dll.make.argtypes=[ptr,C.c_int,C.c_uint64,ptr,ptr];dll.make.restype=ptr
dll.release.argtypes=[ptr];dll.release.restype=None
dll.conj.argtypes=[ptr,ptr,ptr];dll.conj.restype=C.c_int
dll.cent.argtypes=[ptr];dll.cent.restype=C.c_uint64
dll.ngens.argtypes=[ptr];dll.ngens.restype=C.c_int
dll.copygens.argtypes=[ptr,ptr];dll.copygens.restype=None
def arr(a):return np.ascontiguousarray(a,dtype=np.uint16)
def addr(a):return a.ctypes.data
def cycles(a):
    p=a.tolist();seen=bytearray(276);out=[]
    for j in range(276):
        if not seen[j]:
            row=[];x=j
            while not seen[x]:
                row.append(x);seen[x]=1;x=p[x]
            out.append(row)
    return sorted(out,key=lambda a:(-len(a),a[0]))
def shape(a):
    return tuple(map(len,cycles(a)))
def power(a,k):
    if k<0:a=np.argsort(a).astype(np.uint16);k=-k
    p=I
    while k:
        if k&1:p=p[a]
        a=a[a];k//=2
    return p
class Engine:
    def __init__(self,gs,n,g):
        g=arr(g);gs=arr(gs);b=arr(sum(cycles(g),[]))
        self.handle=dll.make(addr(gs),len(gs),n,addr(g),addr(b));self.g=g
        if not self.handle:raise ArithmeticError("transversal order not certified")
    def __del__(self):
        if getattr(self,"handle",None):dll.release(self.handle)
    def transporter(self,h):
        h=arr(h);out=np.empty_like(I)
        if dll.conj(self.handle,addr(h),addr(out)):
            assert np.array_equal(out[self.g],h[out])
            return out
    def central(self):
        c=dll.cent(self.handle)
        out=np.empty((dll.ngens(self.handle),276),dtype=np.uint16)
        dll.copygens(self.handle,addr(out))
        assert all(np.array_equal(a[self.g],self.g[a]) for a in out)
        return c,out
def candidates(gs,seed=82,trials=2400,cap=7):
    rng=np.random.default_rng(seed)
    pool=list(gs)*8;p=I.copy();by={}
    for i in range(trials+100):
        a,b=rng.choice(len(pool),size=2,replace=False)
        pool[a]=pool[a][pool[b]];p=p[pool[a]]
        if i<100:continue
        cyc=cycles(p);o=lcm(*map(len,cyc))
        for d in range(1,o+1):
            if o%d:continue
            sh=tuple(sorted((len(y)//__import__("math").gcd(len(y),d)
                       for y in cyc for _ in range(__import__("math").gcd(len(y),d))),reverse=True))
            if len(by.get(sh,[]))<cap:
                z=power(p,d)
                if not any(np.array_equal(z,t) for t in by.get(sh,[])):
                    by.setdefault(sh,[]).append(z)
    return by
'''
    (work/"coengine.py").write_text(wrapper)
    sys.path.insert(0,str(work.resolve()))
    from coengine import *
    from collections import Counter
    t=time.monotonic()
    by=candidates(GS)
    print("Cycle-shape buckets:",len(by), "orders and bucket counts:",
          sorted(Counter(lcm(*s) for s in by).items()),flush=True)
    reps=[];cs=[];cgens=[];sizes=0
    for s,elts in sorted(by.items(),key=lambda z:(-lcm(*z[0]),z[0])):
        es=[]
        for p in elts:
            if any(e.transporter(p) is not None for e in es):continue
            if np.array_equal(p,I):
                c,gg=N,GS
            else:
                e=Engine(GS,N,p);c,gg=e.central();es.append(e)
            assert c>0 and N%c==0 and c%lcm(*s)==0
            reps.append(p);cs.append(c);cgens.append(gg);sizes+=N//c
            print("class",len(reps),"order",lcm(*s),"centralizer",c,
                  "elapsed",round(time.monotonic()-t,1),flush=True)
            np.savez_compressed(work/"gclasses.npz",reps=arr(reps),
                                c=np.array(cs,dtype=np.int64),
                                **{f"cg{j}":v for j,v in enumerate(cgens)})
    print("Exact represented mass:",sizes,"of",N,"unaccounted:",N-sizes,flush=True)
```
