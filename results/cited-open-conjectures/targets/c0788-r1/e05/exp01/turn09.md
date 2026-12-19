```python
import itertools as it
import ctypes as ct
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
S=np.zeros((65536,17),dtype=np.uint16);S[:,0]=1
for i in range(16):
    p=1<<i
    T[:,p:2*p]=T[:,:p]|(np.uint16(1)<<add[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|T[i,S[:p,:-1]]
stab=np.sum((T==V)*((1<<np.arange(16,dtype=np.uint32))[:,None]),axis=0).astype(np.uint16)
H=[1,5,15,0x0505,0x0f0f]
Q=np.array([16//h.bit_count() for h in H])
classes=[V[(pc==k)&(T.min(axis=0)==V)].astype(np.uint16) for k in range(9)]
O=np.zeros((9,9,5),dtype=np.int16)
z=np.zeros((9,9),dtype=bool)
hist=np.zeros((5,9,9,16))
imgs={}
for l,h in enumerate(H):
    f=np.bitwise_or.reduce(T[[b for b in range(16) if h>>b&1]],axis=0)
    imgs[h]=f
    for k in range(1,9):
        for j in range(k+1):
            ix=classes[k];im=f[S[ix,j]]
            d=pc[im]//h.bit_count()-1
            O[k,j,l]=d.min()
            hist[l,k,j]=np.bincount(d[stab[im]==h],minlength=16)
            if j%4==0:z[k,j]=np.all(S[ix,j]&1)

# Quotient by a subgroup B of order four. A state of a single B-coset
# is the antichain of possible slice shapes, up to translation within B.
# If alternative paths reach the same coset we keep every path guarantee.
class Quot:
    def __init__(self,B):
        self.B=B
        self.cos=sorted(set(map(int,T[:,B])))
        assert self.cos[0]==B
        self.rep=[(a&-a).bit_length()-1 for a in self.cos]
        self.pi=np.array([next(i for i,c in enumerate(self.cos) if c>>b&1) for b in range(16)])
        self.g=np.array([[self.pi[add[a,b]] for b in self.rep] for a in self.rep],dtype=np.uint8)
        self.e=2 if all(self.g[i,i]==0 for i in range(4)) else 4
        self.neg=np.array([np.flatnonzero(row==0)[0] for row in self.g],dtype=np.int16)
        self.maskneg=np.array([sum(1<<int(self.neg[i]) for i in range(4) if x>>i&1)
                               for x in range(16)],dtype=np.uint8)
        self.typemask={}
        for c,r in zip(self.cos,self.rep):
            for x in range(1,1<<16):
                if x&c==x:
                    self.typemask[x]=min(int(T[b,x]) for b in range(16) if int(T[b,c])==B)
        typ=sorted(set(self.typemask.values()),key=lambda x:(x.bit_count(),x))
        tt={x:i for i,x in enumerate(typ)}
        self.typeid=np.zeros(65536,dtype=np.uint8)
        for x,t in self.typemask.items():self.typeid[x]=1<<tt[t]
        def below(x,y):
            return any((int(T[b,x])&y)==int(T[b,x]) for b in range(16) if B>>b&1)
        def minimal(f):
            return sum(1<<i for i,x in enumerate(typ) if f>>i&1 and
                       not any(j!=i and f>>j&1 and below(y,x) for j,y in enumerate(typ)))
        fs=sorted({minimal(f) for f in range(1,1<<len(typ))})
        assert len(fs)<=15
        self.fid={f:i for i,f in enumerate(fs)}
        self.norm=[self.fid[minimal(f)] if f else -1 for f in range(1<<len(typ))]
        self.one=self.fid[1<<tt[1]]
        self.full=self.fid[1<<tt[B]]
        prod=np.zeros((len(fs),len(fs)),dtype=np.uint16)
        for i,f in enumerate(fs):
            for j,g in enumerate(fs):
                a=0
                for l,x in enumerate(typ):
                    if not f>>l&1:continue
                    for n,y in enumerate(typ):
                        if g>>n&1:
                            sm=np.bitwise_or.reduce(T[[b for b in range(16) if x>>b&1],y])
                            a|=int(self.typeid[sm])
                prod[i,j]=1<<self.norm[a]
        self.prod=prod
        # Align the four coset counts by a translation only, preserving orientation.
        vec=np.stack([pc[V&c] for c in self.cos],axis=1).astype(np.int32)
        w=5**np.arange(4,dtype=np.int32)
        code=vec@w
        imgs4=code[T[self.rep]]
        best=imgs4.argmin(axis=0)
        self.shifted=T[np.array(self.rep)[best],V]
        self.key=code[self.shifted]
        self.sigs=[1<<self.one]
        self.sid={self.sigs[0]:0}
        self.cache={}
        self.domcache={}
    def domain(self,h,k,j):
        ky=h,k,j
        if ky in self.domcache:return self.domcache[ky]
        I=classes[k]
        im=imgs[h][S[I,j]]
        ds=pc[im]//h.bit_count()-1
        keep=(stab[im]==h)&(ds<=16//h.bit_count()-2)
        I=I[keep];ds=ds[keep]
        result=[]
        for key in np.unique(self.key[I]):
            ix=self.key[I]==key
            W=self.shifted[I[ix]]
            ids=[]
            for n in range(k+1):
                col=S[W,n];w=0
                for a,c in enumerate(self.cos):
                    vs=col&c
                    if vs.any():
                        assert np.all(vs)
                        f=int(np.bitwise_or.reduce(self.typeid[vs]))
                        w|=1<<(16*a+self.norm[f])
                if w not in self.sid:
                    self.sid[w]=len(self.sigs);self.sigs.append(w)
                ids.append(self.sid[w])
            result.append((int(ds[ix].min()),ids))
        result.sort(key=lambda t:t[0])
        self.domcache[ky]=result
        return result

E=Quot(0x0505);Cyc=Quot(15)
maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3 for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
P=np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p=1<<i;P[:,p:2*p]=P[:,:p]|(1<<maps[:,i:i+1])
@lru_cache(None)
def orientations(g):
    out=[]
    def visit(k,free,sg,seq):
        if k==len(g):
            out.append(seq);return
        seen=set()
        for I in it.combinations([i for i in range(9) if free>>i&1],g[k]):
            h=sum(1<<i for i in I)
            if h in seen:continue
            im=P[sg,h];seen.update(im.tolist())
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
def comp(m):
    return np.array([tuple(y-x-1 for x,y in zip((-1,)+c,c+(12+m-1,)))
                     for c in it.combinations(range(12+m-1),m-1)],dtype=np.int16)
def bounds(s,J,mx):
    ans=np.zeros(len(J))
    for a,q in enumerate(Q):
        I=np.flatnonzero(mx>=q)
        if not len(I):continue
        X=np.zeros((len(I),q-1));X[:,0]=1
        for i,k in enumerate(s):
            f=hist[a,k,J[I,i],:q-1]
            Y=X*f[:,0,None]
            for t in range(1,q-1):
                if f[:,t].any():Y[:,t:]+=X[:,:-t]*f[:,t,None]
            X=Y
        ans[I]+=X.sum(axis=1)
    return ans

src=r'''
#include <cstdint>
#include <algorithm>
#include <vector>
#include <array>
#include <unordered_map>
using namespace std;
using U=uint64_t;using B=unsigned char;
struct Algebra{
 vector<U> sig;
 unordered_map<U,int> ids;
 unordered_map<U,int> cache;
 vector<int> full;
 int g[4][4],nf,fid;
 vector<int>prod;
 int reg(U s){
  auto t=ids.find(s);if(t!=ids.end())return t->second;
  int i=sig.size();ids[s]=i;sig.push_back(s);
  int f=0;for(int a=0;a<4;a++)if((s>>(16*a))&(U(1)<<fid))f|=1<<a;
  full.push_back(f);return i;
 }
 int plus(int a,int b){
  if(a>b)swap(a,b);if(a==0)return b;
  U key=(U(a)<<32)|unsigned(b);
  auto it=cache.find(key);if(it!=cache.end())return it->second;
  U x=sig[a],y=sig[b],z=0;
  for(int i=0;i<4;i++)for(unsigned u=(x>>(16*i))&65535;u;u&=u-1){
   int l=__builtin_ctz(u);
   for(int j=0;j<4;j++)for(unsigned v=(y>>(16*j))&65535;v;v&=v-1)
    z|=U(prod[nf*l+__builtin_ctz(v)])<<(16*g[i][j]);
  }
  int id=reg(z);cache[key]=id;return id;
 }
};
static Algebra A[2];
extern "C" void init(int t,int n,const uint16_t*p,int full,const B*g){
 auto&a=A[t];a.nf=n;a.prod.assign(p,p+n*n);a.fid=full;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)a.g[i][j]=g[i*4+j];
}
struct Pat{array<B,9> j{};int key,neg;};
extern "C" int run(int t,int e,int m,int n,const B*js,int budget,const int*off,const int*data,
 const U*sig,const B*neg,long long*out,int limit){
 auto&a=A[t];int D[9][128][10],cnt[9],idx[9],mn[10],sel[9];
 for(int i=0;i<m;i++){
  idx[i]=i;cnt[i]=off[i+1]-off[i];if(!cnt[i])return 0;
  if(cnt[i]>128)return -2;
  for(int l=0;l<cnt[i];l++){
   const int*q=data+10*(off[i]+l);
   D[i][l][0]=q[0];
   for(int j=0;j<9;j++)D[i][l][j+1]=a.reg(sig[q[j+1]]);
  }
 }
 sort(idx,idx+m,[&](int i,int j){return cnt[i]<cnt[j];});
 mn[m]=0;for(int d=m-1;d>=0;d--)mn[d]=mn[d+1]+D[idx[d]][0][0];
 if(mn[0]>budget)return 0;
 vector<Pat> pats(n);
 for(int k=0;k<n;k++){
  auto&p=pats[k];int u=0,v=0;
  for(int i=0;i<m;i++){
   int j=p.j[i]=js[k*m+i];
   if(i){u|=(j&(e-1))<<(2*i-2);v|=((-j)&(e-1))<<(2*i-2);}
  }
  p.neg=v<u;p.key=min(u,v);
 }
 // Test cheap coefficient collisions first, especially constant coefficients.
 vector<int> freq(65536);
 for(auto&p:pats)freq[p.key]++;
 stable_sort(pats.begin(),pats.end(),[&](auto&x,auto&y){
  if(!x.key!=!y.key)return !x.key;
  return freq[x.key]>freq[y.key];
 });
 static int epoch=0,st[65536],forbid[65536];++out[0];
 auto dfs=[&](auto&&self,int d,int left)->int{
  if(d==m){
   if(++out[1]>limit)return -1;
   ++epoch;for(auto&p:pats){
    int id=0;
    for(int i=0;i<m;i++)id=a.plus(id,D[i][sel[i]][1+p.j[i]]);
    int f=a.full[id];if(!f)continue;
    int k=p.key;if(st[k]!=epoch){st[k]=epoch;forbid[k]=0;}
    f=forbid[k]|=(p.neg?neg[f]:f);
    if(f==15 || (!k&&(f&1)))return 0;
    if(e==4 && !(k&0x5555)){
     int even=1;for(int i=0;i<4;i++)even|=1<<a.g[i][i];
     if((f&even)==even)return 0;
    }
   }
   return 1; // One unresolved projected type suffices to leave the branch open.
  }
  int i=idx[d];
  for(int l=0;l<cnt[i];l++){
   int v=left-D[i][l][0];if(v<mn[d+1])break;
   sel[i]=l;int r=self(self,d+1,v);if(r)return r;
  }return 0;
 };
 return dfs(dfs,0,budget);
}
'''
def argdom(q,h,s,anc):
    ds=[q.domain(h,k,int(j)) for k,j in zip(s,anc)]
    offsets=np.cumsum([0]+list(map(len,ds)),dtype=np.int32)
    data=np.array([[c]+ids+[0]*(9-len(ids)) for d in ds for c,ids in d],dtype=np.int32)
    return offsets,data

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"f.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"f.cpp"),"-o",str(path/"f.so")],check=True)
    lib=ct.CDLL(str(path/"f.so"));p=ct.c_void_p;i=ct.c_int
    lib.init.argtypes=[i,i,p,i,p];lib.init.restype=None
    lib.run.argtypes=[i,i,i,i,p,i,p,p,p,p,p,i];lib.run.restype=i
    for t,q in enumerate((E,Cyc)):
        lib.init(t,len(q.prod),q.prod.ctypes.data,q.full,q.g.ctypes.data)
        # Intern the singleton at internal index 0 before any other signature.
        off=np.array([0,1],np.int32);data=np.zeros(10,np.int32);gs=np.array(q.sigs,np.uint64)
        zz=np.zeros(1,np.uint8);oo=np.zeros(2,np.int64)
        lib.run(t,q.e,1,1,zz.ctypes.data,0,off.ctypes.data,data.ctypes.data,gs.ctypes.data,q.maskneg.ctypes.data,oo.ctypes.data,1)
    stat=Counter();examples=[];cells=Counter()
    for m in (9,8,7,6,5):
        if time.monotonic()-start>228:break
        for s in parts(25,8,m):
            if time.monotonic()-start>242:break
            L=np.array(s,dtype=np.int32)
            rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
            J=comp(m);J=J[np.all(J<=L,axis=1)]
            OJ=sum(O[k,J[:,i]] for i,k in enumerate(s))
            mx=np.max(np.where(OJ<Q-1,Q,0),axis=1)
            fixed=np.all((J%4==0)&z[L[None,:],J],axis=1)
            valid=((rows%3 @ J.T)%3==0)&((rows//3 @ J.T)%3==0)
            use=~valid[:,(mx<=2)|fixed].any(axis=1)
            if not use.any():continue
            order=np.argsort(bounds(s,J,mx),kind="stable")
            for r,v in zip(rows[use],valid[use]):
                ix=order[v[order]];anc=J[ix[0]]
                js=np.ascontiguousarray(J[ix],dtype=np.uint8)
                fail=[]
                for l,(h,index) in enumerate(zip(H,Q)):
                    if index>mx[ix[0]]:continue
                    t=int(h==15);q=(E,Cyc)[t]
                    off,data=argdom(q,h,s,anc)
                    if len(data)==0 or np.any(np.diff(off)==0):continue
                    gs=np.array(q.sigs,dtype=np.uint64);oo=np.zeros(2,np.int64)
                    ret=lib.run(t,q.e,m,len(js),js.ctypes.data,int(index)-2,off.ctypes.data,
                                data.ctypes.data,gs.ctypes.data,q.maskneg.ctypes.data,oo.ctypes.data,oo.ctypes.data if False else 30000)
                    assert ret!=-2
                    if ret:fail.append(h)
                    cells[m,h,"branches"]+=int(oo[0]);cells[m,h,"leaves"]+=int(oo[1])
                    cells[m,h,"live"]+=int(ret==1);cells[m,h,"capped"]+=int(ret<0)
                stat[m,"tested"]+=1;stat[m,"ruled out"]+=not fail
                if fail and len(examples)<10:examples.append((s,r.tolist(),anc.tolist(),fail))
        print("support",m,"profiles tested, completely excluded",stat[m,"tested"],stat[m,"ruled out"],
              "subgroup (branches, projected leaves, live, capped):",
              [(h,[cells[m,h,k] for k in ("branches","leaves","live","capped")]) for h in H],
              "elapsed",round(time.monotonic()-start,1),flush=True)
    print("first incomplete projected branches (not candidates):",examples)
```
