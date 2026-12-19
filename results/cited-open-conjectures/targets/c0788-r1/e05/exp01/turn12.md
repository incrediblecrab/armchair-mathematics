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
S=np.zeros((65536,17),dtype=np.uint16);S[:,0]=1
for i in range(16):
    p=1<<i
    T[:,p:2*p]=T[:,:p]|(np.uint16(1)<<add[:,i:i+1])
for i in range(16):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|T[i,S[:p,:-1]]
stab=np.sum((T==V)*((1<<np.arange(16,dtype=np.uint32))[:,None]),axis=0).astype(np.uint16)
canon=T.min(axis=0)
cl=[V[(pc==k)&(canon==V)] for k in range(9)]
H=(1,5,15,0x0505,0x0f0f)
Q=np.array([16//h.bit_count() for h in H])
fills={h:np.bitwise_or.reduce(T[[b for b in range(16) if h>>b&1]],axis=0) for h in H}
O=np.zeros((9,9,5),dtype=np.int16)
z=np.zeros((9,9),dtype=bool)
hist=np.zeros((5,9,9,16))
for l,h in enumerate(H):
    for k in range(1,9):
        for j in range(k+1):
            im=fills[h][S[cl[k],j]]
            d=pc[im]//h.bit_count()-1
            O[k,j,l]=d.min()
            hist[l,k,j]=np.bincount(d[stab[im]==h],minlength=16)
            if j%4==0:z[k,j]=np.all(S[cl[k],j]&1)

class Quot:
    def __init__(self,B):
        self.B=B
        self.e=2 if B==0x0505 else 4
        if self.e==2:
            rep=[0,1,4,5]
        else:
            a=next(x for x in range(16) if not (B>>int(add[x,x])&1))
            rep=[0,a,int(add[a,a]),int(add[add[a,a],a])]
        self.cos=[int(T[r,B]) for r in rep]
        assert len(set(self.cos))==4
        self.pi=np.array([next(i for i,c in enumerate(self.cos) if c>>b&1) for b in range(16)])
        self.g=np.array([[self.pi[add[a,b]] for b in rep] for a in rep],dtype=np.uint8)
        labels={}
        for c in self.cos:
            x=c
            while x:
                labels[x]=min(int(T[b,x]) for b in range(16) if T[b,c]==B)
                x=(x-1)&c
        typ=sorted(set(labels.values()),key=lambda x:(x.bit_count(),x))
        tt={x:i for i,x in enumerate(typ)}
        self.typeid=np.zeros(65536,dtype=np.uint8)
        for x,t in labels.items():self.typeid[x]=1<<tt[t]
        def below(x,y):
            return any((int(T[b,x])&y)==int(T[b,x]) for b in range(16) if B>>b&1)
        def minimal(f):
            return sum(1<<i for i,x in enumerate(typ) if f>>i&1 and
                       not any(j!=i and f>>j&1 and below(y,x) for j,y in enumerate(typ)))
        fs=sorted({minimal(f) for f in range(1,1<<len(typ))})
        assert len(fs)<=16
        fid={f:i for i,f in enumerate(fs)}
        self.norm=[fid[minimal(f)] if f else -1 for f in range(1<<len(typ))]
        self.one=fid[1<<tt[1]]
        self.full=fid[1<<tt[B]]
        self.prod=np.zeros((len(fs),len(fs)),dtype=np.uint16)
        for i,f in enumerate(fs):
            for j,g in enumerate(fs):
                a=0
                for l,x in enumerate(typ):
                    if f>>l&1:
                        for n,y in enumerate(typ):
                            if g>>n&1:
                                sm=np.bitwise_or.reduce(T[[b for b in range(16) if x>>b&1],y])
                                a|=int(self.typeid[sm])
                self.prod[i,j]=1<<self.norm[a]
        self.force={}
        for h in H:
            self.force[h]=sum(1<<i for i,f in enumerate(fs)
                if all(np.bitwise_or.reduce(T[[b for b in range(16) if (h&B)>>b&1],x])==B
                       for j,x in enumerate(typ) if f>>j&1))
        counts=np.stack([pc[V&c] for c in self.cos],axis=1).astype(np.int32)
        code=counts@(5**np.arange(4,dtype=np.int32))
        self.shifted=T[np.array(rep)[code[T[rep]].argmin(axis=0)],V]
        self.key=code[self.shifted]
        self.sigs=[1<<self.one]
        self.sid={self.sigs[0]:0}
    @lru_cache(None)
    def domain(self,h,k,j):
        I=cl[k]
        im=fills[h][S[I,j]]
        ds=pc[im]//h.bit_count()-1
        keep=(stab[im]==h)&(ds<=16//h.bit_count()-2)
        I,ds=I[keep],ds[keep]
        result=[]
        for key in np.unique(self.key[I]):
            ix=self.key[I]==key
            W=self.shifted[I[ix]]
            ids=[]
            for n in range(k+1):
                w=0
                for a,c in enumerate(self.cos):
                    vs=S[W,n]&c
                    if vs.any():
                        assert np.all(vs)
                        f=int(np.bitwise_or.reduce(self.typeid[vs]))
                        w|=1<<(16*a+self.norm[f])
                if w not in self.sid:
                    self.sid[w]=len(self.sigs);self.sigs.append(w)
                ids.append(self.sid[w])
            # All original shapes in this domain may have additional
            # common purity directions invisible in the quotient by B.
            dirs=0
            for b,direction in enumerate((0x0f0f,0x5555,0xa5a5)):
                assert direction.bit_count()==8 and stab[direction]==direction
                if np.all(((W&direction)==0)|((W&direction)==W)):dirs|=1<<b
            result.append((int(ds[ix].min()),dirs,tuple(ids+[0]*(9-len(ids)))))
        return sorted(result)
# x+y even has rows 0101,1010,0101,1010 in little-endian bit order.
assert int(stab[0xa5a5])==0xa5a5
Bs=[0x0505,15,0x1111,0x8421]
qs=[Quot(b) for b in Bs]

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
            u=P[sg,h];seen.update(u.tolist())
            visit(k+1,free^h,sg[u==h],seq+I)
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
#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using B=unsigned char;
struct Algebra{
 vector<U> sig;vector<int> full,supp;unordered_map<U,int> ids,cache;
 int g[4][4],nf,fid;vector<int> prod;
 int reg(U s){
  auto t=ids.find(s);if(t!=ids.end())return t->second;
  int i=sig.size();ids[s]=i;sig.push_back(s);int f=0,v=0;
  for(int a=0;a<4;a++){unsigned u=(s>>(16*a))&65535;
   if(u)v|=1<<a;if((u>>fid)&1)f|=1<<a;}
  full.push_back(f);supp.push_back(v);return i;
 }
 int plus(int a,int b){
  if(a>b)swap(a,b);if(!a)return b;
  U key=(U(a)<<32)|unsigned(b);auto t=cache.find(key);
  if(t!=cache.end())return t->second;
  U x=sig[a],y=sig[b],z=0;
  for(int i=0;i<4;i++)for(unsigned u=(x>>(16*i))&65535;u;u&=u-1)
   for(int j=0;j<4;j++)for(unsigned v=(y>>(16*j))&65535;v;v&=v-1)
    z|=U(prod[nf*__builtin_ctz(u)+__builtin_ctz(v)])<<(16*g[i][j]);
  int r=reg(z);cache[key]=r;return r;
 }
};
static Algebra A[4];
extern "C" void init(int t,int n,const uint16_t*p,int full,const B*g,U identity){
 auto&a=A[t];a.nf=n;a.prod.assign(p,p+n*n);a.fid=full;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)a.g[i][j]=g[i*4+j];
 a.reg(identity);
}
static bool eq(int*b,int v){
 while(v>1){
  int i=31-__builtin_clz((unsigned)v);
  if(!b[i]){b[i]=v;return true;}v^=b[i];
 }return !v;
}
template<class F>static bool solutions(int n,int*b,int x,int i,F &f){
 if(i==n)return f(x);
 int v=b[i+1];
 if(v)return solutions(n,b,x|(((v&1)^__builtin_parity((unsigned)((v>>1)&x)))<<i),i+1,f);
 return solutions(n,b,x,i+1,f)||solutions(n,b,x|(1<<i),i+1,f);
}
struct Pat{array<B,9> j{};int key,neg;bool anchor;};
struct C{int odd,hi,f;};
static int stamp,st[65536],forbid[65536];
static bool place(int e,int d,const vector<int>&keys){
 int base[18]={};vector<C> extra;
 for(int key:keys){
  int u=0,v=0;
  for(int i=0;i<d;i++){u|=((key>>(2*i))&1)<<i;v|=((key>>(2*i+1))&1)<<i;}
  int f=15^forbid[key];
  if(e==2){
   if(__builtin_popcount((unsigned)f)==3){extra.push_back({u,0,f});continue;}
   for(int a=1;a<4;a++){
    int vals=0;for(int b=0;b<4;b++)if(f>>b&1)vals|=1<<__builtin_parity((unsigned)(a&b));
    if(vals!=3 && !eq(base,((((a&1)?u:0)|((a&2)?(u<<d):0))<<1)|(vals==2)))return false;
   }
  }else{
   int p=((f&5)!=0)+2*((f&10)!=0);
   if(p!=3 && !eq(base,(u<<1)|(p==2)))return false;
   extra.push_back({u,v,f});
  }
 }
 if(e==2){
  auto check=[&](int w){
   for(auto &c:extra){
    int a=__builtin_parity((unsigned)(w&c.odd))+2*__builtin_parity((unsigned)((w>>d)&c.odd));
    if(!(c.f>>a&1))return false;
   }return true;
  };return solutions(2*d,base,0,0,check);
 }
 auto check=[&](int x){
  int hi[10]={};
  for(auto &c:extra){
   int a=(-__builtin_popcount((unsigned)(x&c.odd))-2*__builtin_parity((unsigned)(x&c.hi)))&3;
   int p=((c.f>>a)&1)+2*((c.f>>(a^2))&1);
   if(!p || (p!=3 && !eq(hi,(c.odd<<1)|(p==2))))return false;
  }return true;
 };return solutions(d,base,0,0,check);
}
extern "C" int run(int t,int e,int m,int n,const B*js,int pos,int budget,const int*off,const int*data,
 const U*sig,int hmask,int hsize,int force,long long*out,int limit){
 auto&a=A[t];int D[9][128][11],cnt[9],idx[9],mn[10],sel[9],allpure=7;
 for(int i=0;i<m;i++){
  idx[i]=i;cnt[i]=off[i+1]-off[i];if(!cnt[i])return 0;
  if(cnt[i]>128)return -2;
  int pure=7;
  for(int l=0;l<cnt[i];l++){
   const int*q=data+11*(off[i]+l);D[i][l][0]=q[0];pure&=(D[i][l][1]=q[1]);
   for(int j=0;j<9;j++)D[i][l][j+2]=a.reg(sig[q[j+2]]);
  }
  allpure&=pure;
 }
 if(allpure){out[4]++;return 0;}
 sort(idx,idx+m,[&](int i,int j){return cnt[i]<cnt[j];});
 mn[m]=0;for(int d=m-1;d>=0;d--)mn[d]=mn[d+1]+D[idx[d]][0][0];
 if(mn[0]>budget)return 0;
 vector<Pat> pats(n);
 static int freq[65536];
 for(int k=0;k<n;k++){
  auto&p=pats[k];int u=0,v=0;p.anchor=(k==pos);
  for(int i=0;i<m;i++){
   int j=p.j[i]=js[k*m+i];
   if(i){u|=(j&(e-1))<<(2*i-2);v|=((-j)&(e-1))<<(2*i-2);}
  }
  p.neg=v<u;p.key=min(u,v);freq[p.key]=0;
 }
 for(auto&p:pats)freq[p.key]++;
 stable_sort(pats.begin(),pats.end(),[&](auto&x,auto&y){
  if(x.anchor!=y.anchor)return x.anchor;
  if(bool(x.key)!=bool(y.key))return !x.key;
  return freq[x.key]>freq[y.key];
 });
 int trans[16][4]={},ng[16]={};
 for(int f=0;f<16;f++)for(int i=0;i<4;i++)if(f>>i&1){
  for(int b=0;b<4;b++)trans[f][b]|=1<<a.g[i][b];
  ng[f]|=1<<(e==2?i:((-i)&3));
 }
 ++out[0];
 auto dfs=[&](auto&&self,int d,int left,int dirs)->int{
  if(d==m){
   if(++out[1]>limit)return -1;
   if(dirs){out[5]++;return 0;}
   ++stamp;vector<int>keys;
   for(auto&p:pats){
    int id=0;for(int i=0;i<m;i++)id=a.plus(id,D[i][sel[i]][2+p.j[i]]);
    int f=a.full[id];
    if(p.anchor){
     int supp=a.supp[id],spstab=0;
     for(int b=0;b<4;b++)if(trans[supp][b]==supp)spstab|=1<<b;
     if((spstab&hmask)!=hmask)return 0;
     for(int b=0;b<4;b++)if(((a.sig[id]>>(16*b))&65535)&force)f|=1<<b;
     int fh=0;for(int b=0;b<4;b++)if(hmask>>b&1)fh|=trans[f][b];f=fh;
     if(f==supp && 4*__builtin_popcount((unsigned)spstab)!=hsize)return 0;
    }
    if(!f)continue;
    int k=p.key;
    if(st[k]!=stamp){st[k]=stamp;forbid[k]=0;keys.push_back(k);}
    f=forbid[k]|=(p.neg?ng[f]:f);
    if(f==15 || (!k&&(f&1)) || (e==4 && !(k&0x5555) && (f&5)==5))return 0;
   }
   ++out[2];if(!place(e,m-1,keys))return 0;
   ++out[3];return 1;
  }
  int i=idx[d];
  for(int l=0;l<cnt[i];l++){
   int v=left-D[i][l][0];if(v<mn[d+1])break;
   sel[i]=l;int r=self(self,d+1,v,dirs&D[i][l][1]);if(r)return r;
  }return 0;
 };return dfs(dfs,0,budget,7);
}
'''
def argdom(q,h,s,anc):
    ds=[q.domain(h,k,int(j)) for k,j in zip(s,anc)]
    offsets=np.cumsum([0]+list(map(len,ds)),dtype=np.int32)
    data=np.array([[c,dirs,*ids] for d in ds for c,dirs,ids in d],dtype=np.int32)
    return offsets,data

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"f.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"f.cpp"),"-o",str(path/"f.so")],check=True)
    lib=ct.CDLL(str(path/"f.so"));p=ct.c_void_p;i=ct.c_int
    lib.init.argtypes=[i,i,p,i,p,ct.c_uint64];lib.init.restype=None
    lib.run.argtypes=[i,i,i,i,p,i,i,p,p,p,i,i,i,p,i];lib.run.restype=i
    for t,q in enumerate(qs):
        lib.init(t,len(q.prod),q.prod.ctypes.data,q.full,q.g.ctypes.data,q.sigs[0])
    stat=Counter();res=Counter();examples=[]
    for m in (9,8,7,6,5):
        for s in parts(25,8,m):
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
                ix=order[v[order]]
                js=np.ascontiguousarray(J[ix],dtype=np.uint8)
                stat[m,"input"]+=1
                seen=set();first=None;solved=False
                for pos,jindex in enumerate(ix):
                    anc=J[jindex]
                    key=tuple(np.minimum(anc,L-anc))
                    if key in seen:continue
                    seen.add(key);fail=[]
                    for h,index in zip(H,Q):
                        if index>mx[jindex]:continue
                        for t in ((1,0,2,3) if h==15 else (0,1,2,3)):
                            q=qs[t];off,data=argdom(q,h,s,anc)
                            if np.any(np.diff(off)==0):break
                            gs=np.array(q.sigs,dtype=np.uint64);oo=np.zeros(6,np.int64)
                            hmask=sum(1<<int(b) for b in set(q.pi[[b for b in range(16) if h>>b&1]]))
                            ret=lib.run(t,q.e,m,len(js),js.ctypes.data,pos,int(index)-2,
                                off.ctypes.data,data.ctypes.data,gs.ctypes.data,hmask,h.bit_count(),
                                q.force[h],oo.ctypes.data,100000)
                            assert ret!=-2
                            stat[m,"leaves"]+=int(oo[1])
                            stat[m,"joint"]+=int(oo[2])
                            stat[m,"pure roots"]+=int(oo[4])
                            stat[m,"pure leaves"]+=int(oo[5])
                            stat[m,"caps"]+=ret<0
                            if not ret:break
                        else:fail.append(h)
                    if first is None:
                        first=tuple(fail);stat[m,"first excluded"]+=not first
                    if not fail:
                        solved=True;break
                    if len(seen)>=8 or time.monotonic()-start>210:break
                if solved:stat[m,"excluded"]+=1
                else:
                    res[m,first]+=1
                    if len(examples)<30:examples.append((s,r.tolist(),first,js[0].tolist()))
        print("support",m,{k:stat[m,k] for k in ("input","first excluded","excluded","leaves","joint","pure roots","pure leaves","caps")},
              "unresolved",[(h,n) for (a,h),n in res.items() if a==m],
              "elapsed",round(time.monotonic()-start,1),flush=True)
    print("first incomplete profiles (not candidates):",examples)
```
