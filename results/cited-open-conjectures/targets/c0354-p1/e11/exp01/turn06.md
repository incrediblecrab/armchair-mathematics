```python
from math import comb
from functools import cache
from time import monotonic
from hashlib import sha256
from pathlib import Path
import tempfile, subprocess, shutil, ctypes as ct, zlib, base64
import numpy as np

# A replayable, multi-weight zero-top cover. The same ordered graph handles a
# whole batch of (p,q)'s; only the integer demands on its vertices change.
module = r'''
from math import comb
from functools import cache
from hashlib import sha256
from time import monotonic
from pathlib import Path
import tempfile, subprocess, shutil, ctypes as ct
import numpy as np
start=monotonic()
J=range(16); pm=[(1<<j)-1 for j in J]
pc=np.array([i.bit_count() for i in range(32768)],dtype=np.int8)
ab=[(a,b) for a in range(7) for b in range(7-a)]
H=[32768,12952,6946,2942,940,212,30,12952,5119,2030,680,169,27,6946,2030,584,134,23,2942,680,134,20,940,169,23,212,27,30]
@cache
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@cache
def L(n,k):return sum(C(n,i) for i in range(k+1))
def bench(p,q):return [2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8)]
def pack(arr):return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def bits(m):
    while m:
        v=m&-m;yield v.bit_length()-1;m^=v
def planted(u,r):
    a,s,b=u
    return (s&pm[2*r]).bit_count()>=a+r and (s>>(2*r+1)).bit_count()+b<=7-r
def types():
    V=[]
    for s in range(32768):
        h=max(2*(s&m).bit_count()-j for j,m in enumerate(pm))
        for a,b in ab:
            if h>=max(2*a,2*(s.bit_count()+b)-15):V.append((a,s,b))
    return V
class Graph:
    def __init__(self,V):
        a,s,b=np.asarray(V,dtype=np.int32).T;k=pc[s]
        f=[];g=[]
        for j,m in enumerate(pm):
            c=pc[s&m]
            f.append([pack(c-a>=h) for h in range(23)])
            g.append([pack(15-j-k+c-b>=h) for h in range(23)])
        self.data=[]
        for a,s,b in V:
            z=[(j,(s&pm[j]).bit_count()) for j in J if j in (0,15) or ((s>>(j-1))&3)==1]
            self.data.append(([f[j][j-c+a] for j,c in z],[g[j][s.bit_count()-c+b] for j,c in z]))
    def row(self,i):
        u,v=self.data[i];x=y=0
        for z in u:x|=z
        for z in v:y|=z
        return x&y

def priority():
    V=types();G=Graph(V);n=len(V)
    a,s,b=np.asarray(V,dtype=np.int32).T
    masks=[pack((a==x)&(b==y)) for x,y in ab];ks=[pack(pc[s]==k) for k in J]
    def rk(k,t):
        if t<=0:return C(15,k)
        if t>k:return 0
        return max(sum(C(t+2*r,i)*C(15-t-2*r,k-i) for i in range(t+r,min(k,t+2*r)+1)) for r in range((15-t)//2+1))
    rc=[[rk(k,max(2*a,2*k-15+2*b)) for k in J] for a,b in ab]
    def cap(D):
        v=[]
        for i,m in enumerate(masks):
            E=D&m;n=E.bit_count()
            if n>H[i]//2:n=sum(min(c,(E&k).bit_count()) for c,k in zip(rc[i],ks) if c)
            v.append(min(n,H[i]))
        return v
    P=[];w=[];B=[]
    for q in range(2,154):
        for p in range(2,min(q,107)+1):
            v=[C(p,a)*C(q,b) for a,b in ab];h=max(bench(p,q))
            if sum(x*y for x,y in zip(v,H))>h:P.append((p,q));w.append(v);B.append(h)
    w=np.array(w,dtype=np.int64);B=np.array(B,dtype=np.int64);failed=np.zeros(len(P),bool)
    D=(1<<n)-1
    for t in (6,5):
        seq=sorted(np.flatnonzero(a+b==t).tolist(),key=lambda i:((D&G.row(i)).bit_count(),i))
        for i in seq:
            E=D&G.row(i);v=cap(E)
            failed|=(w[:,ab.index((V[i][0],V[i][2]))]>0)&(w@v>B)
            D^=1<<i
    failed|=w@cap(D)>B
    P=[p for p,f in zip(P,failed) if f];assert len(P)==746
    return P

class Universal:
    def __init__(self):
        V=types();G=Graph(V)
        bucket={};reps=[];counts=[];memb=[]
        for i,u in enumerate(V):
            n=G.row(i);key=hash(n)
            for g in bucket.get(key,()):
                if G.row(reps[g])==n:break
            else:
                g=len(reps);reps.append(i);bucket.setdefault(key,[]).append(g)
                counts.append([0]*28);memb.append(0)
            counts[g][ab.index((u[0],u[2]))]+=1
            memb[g]|=sum(1<<r for r in range(8) if planted(u,r))
        self.R=[V[i] for i in reps];self.counts=np.asarray(counts,dtype=np.int32)
        self.G=Graph(self.R);self.mem=np.array(memb,dtype=np.int32)
        self.full=(1<<len(reps))-1
    def weights(self,p,q):return self.counts@np.asarray([C(p,a)*C(q,b) for a,b in ab],dtype=np.int64)
'''
native=r'''
#include <vector>
#include <cstdint>
#include <cstring>
#include <algorithm>
using Q=uint64_t;
struct Graph {
  int n,k,blocks,cut;
  // Sparse word positions with identical masks coalesced into runs.
  std::vector<int> ofs;
  std::vector<uint16_t> lo,hi;
  std::vector<Q> val;
  Graph(int n,int cut):n(n),k((n+63)/64),cut(cut){ofs.push_back(0);}
  void add(const Q*x) {
    for(int j=0;j<k;){
      Q v=x[j];int l=j++;
      while(j<k && x[j]==v)++j;
      if(v){lo.push_back(l);hi.push_back(j);val.push_back(v);}
    }
    ofs.push_back(val.size());
  }
  int find(int i,const Q*T,int l,int h){
    if(l>=h)return -1;
    for(int t=ofs[i];t<ofs[i+1];t++){
      int z=std::max(l>>6,(int)lo[t]),e=std::min((h+63)>>6,(int)hi[t]);
      for(;z<e;z++){
        Q v=T[z]&val[t];
        if(z==(l>>6))v&=~Q(0)<<(l&63);
        if(z==((h-1)>>6) && (h&63))v&=(Q(1)<<(h&63))-1;
        if(v)return 64*z+__builtin_ctzll(v);
      }
    }
    return -1;
  }
  void put(int i,Q*x,int l,int h){
    for(int t=ofs[i];t<ofs[i+1];t++){
      int z=std::max(l,(int)lo[t]),e=std::min(h,(int)hi[t]);
      for(;z<e;z++)x[z]|=val[t];
    }
  }
  // Restrict an already sparse candidate list in place.
  void filt(int i,std::vector<int>&pos,Q*x){
    int w=0,t=ofs[i],end=ofs[i+1];
    for(int z:pos){
      while(t<end && hi[t]<=z)++t;
      if(t==end)break;
      if(lo[t]<=z && (x[z]&=val[t]))pos[w++]=z;
    }
    pos.resize(w);
  }
  Q solve(const Q*W,Q*stats) {
    std::vector<Q>w(W,W+n),A(k),x(k),buf(k);
    std::vector<int>C,pos;
    for(int i=0;i<n;i++)if(w[i])A[i>>6]|=Q(1)<<(i&63);
    Q upper=0,nb=0,checks=0;int l=0;
    while(l<cut){
      while(l<cut&&!w[l])++l;
      if(l==cut)break;
      int i=l;C.clear();C.push_back(i);
      int a=find(i,A.data(),cut,n);
      if(a>=0)C.push_back(a);
      int last=(cut+63)/64;
      // Anchor conflicts tend to be sparser than outsider conflicts.
      int seed=a<0?i:a;
      pos.clear();
      for(int t=ofs[seed];t<ofs[seed+1];t++){
        for(int z=std::max(l>>6,(int)lo[t]);z<std::min(last,(int)hi[t]);z++){
          Q v=val[t]&A[z];
          if(z==last-1 && (cut&63))v&=(Q(1)<<(cut&63))-1;
          if(v){x[z]=v;pos.push_back(z);}
        }
      }
      if(a>=0)filt(i,pos,x.data());
      while(!pos.empty()){
        int j=pos[0]*64+__builtin_ctzll(x[pos[0]]);
        C.push_back(j);filt(j,pos,x.data());
      }
      Q m=w[i];for(int j:C)m=std::min(m,w[j]);
      for(int j:C)if(!(w[j]-=m))A[j>>6]^=Q(1)<<(j&63);
      upper+=m;++nb;checks+=C.size()*(C.size()-1)/2;
    }
    for(int i=cut;i<n;i++)if(w[i]){upper+=w[i];++nb;}
    stats[0]=nb;stats[1]=checks;return upper;
  }
};
extern "C" {
void* mk(int n,int cut){return new Graph(n,cut);}
void add(void*g,const Q*x){((Graph*)g)->add(x);}
Q run(void*g,const Q*w,Q*s){return ((Graph*)g)->solve(w,s);}
Q size(void*g){return ((Graph*)g)->val.size();}
void delg(void*g){delete (Graph*)g;}
}
'''
tail=r'''
def library(tmp,src):
    cpp=Path(tmp)/"bins.cpp";so=Path(tmp)/"bins.so";cpp.write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    if not cc:raise RuntimeError("no local C++ compiler")
    subprocess.run([cc,"-O3","-std=c++17","-fPIC","-shared",str(cpp),"-o",str(so)],check=True)
    lib=ct.CDLL(str(so));ptr=ct.c_void_p
    for name,args,ret in [("mk",[ct.c_int,ct.c_int],ptr),("add",[ptr,ptr],None),
                          ("run",[ptr,ptr,ptr],ct.c_uint64),("size",[ptr],ct.c_uint64),("delg",[ptr],None)]:
        f=getattr(lib,name);f.argtypes=args;f.restype=ret
    return lib
def run_batch(U,lib,r,pairs,restriction=None,mode=0):
    R=U.R;n=len(R);G=U.G
    D=U.full if restriction is None else restriction
    A=pack((U.mem&(1<<r))!=0)&D
    O=D&~A
    ax=set(bits(A));vec=[]
    for i in bits(D):
        h=(O if i in ax else A)&~G.row(i)
        vec.append((i in ax,h.bit_count(),-int(U.mem[i]).bit_count(),R[i],i))
    vec.sort();ix=np.array([x[-1] for x in vec],dtype=np.int32)
    R2=[R[i] for i in ix];G2=Graph(R2);n=len(ix);f=(1<<n)-1
    cut=n-len(ax);g=lib.mk(n,cut);length=((n+63)//64)*8
    for i in range(n):
        inc=f^G2.row(i);assert not ((inc>>i)&1)
        if i>=cut:assert inc>>cut==0
        lib.add(g,inc.to_bytes(length,"little"))
    print("ORDER",r,"vertices",n,"nonanchor",cut,"runs",lib.size(g),"t",round(monotonic()-start,1),flush=True)
    res=[];st=np.zeros(2,dtype=np.uint64)
    for p,q in pairs:
        w=np.ascontiguousarray(U.weights(p,q)[ix],dtype=np.uint64)
        b=max(bench(p,q));v=lib.run(g,w.ctypes.data,st.ctypes.data)
        assert v>=sum(map(int,w[cut:]))
        res.append((p,q,v,b,int(st[0]),int(st[1])))
    lib.delg(g)
    return res
'''
module += "\nNATIVE="+repr(native)+"\n"+tail
blob=base64.b85encode(zlib.compress(module.encode(),9)).decode()
print("REPLAY_MODULE_BASE85",blob,flush=True)
ns={}
exec(module,ns)
P=ns["priority"]()
U=ns["Universal"]()
print("GRAPH",len(U.R),"pairs",len(P),"setup",round(monotonic()-ns["start"],1),flush=True)
with tempfile.TemporaryDirectory() as tmp:
    lib=ns["library"](tmp,native)
    for r in (3,2,1,0):
        group=[(p,q) for p,q in P if ns["bench"](p,q).index(max(ns["bench"](p,q)))==r]
        if not group:continue
        group.sort()
        picks=[group[i] for i in sorted(set(np.linspace(0,len(group)-1,min(9,len(group)),dtype=int).tolist()))]
        t=monotonic()
        out=ns["run_batch"](U,lib,r,picks)
        print("PILOT",r,"group",len(group),"(p,q,upper-B,bins)",[(p,q,v-b,k) for p,q,v,b,k,_ in out],
              "batch seconds",round(monotonic()-t,2),flush=True)
        if monotonic()-ns["start"]>195:break
```
