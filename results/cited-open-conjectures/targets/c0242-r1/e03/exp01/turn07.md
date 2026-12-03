```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import ctypes as C
import subprocess
import numpy as np
from sympy import primerange

n, anchor = 8194, 5581
deadline = monotonic() + 263
src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint64_t; using I=uint32_t;
constexpr U E=0x1000100010001ULL;
inline U add(U x,U y,I p){U z=x+y;return z-p*(((z+(32768-p)*E)>>15)&E);}
std::vector<U> subs(const U*c,int d,I p){
 std::vector<U> v(size_t(1)<<d);
 for(int i=0;i<d;i++)for(I j=0;j<(1u<<i);j++)v[(1u<<i)+j]=add(v[j],c[i],p);
 return v;
}
struct V{U k;I a;};
struct Parts{
 int d;I p;std::vector<U>a,b;std::vector<V>A,B;std::vector<I>ix,freq;
 Parts(const U*c,int g,I p):d(g/2),p(p),a(subs(c,d,p)),b(subs(c+d,g-d,p)),ix(p+1),freq(p){
  for(I i=0;i<a.size();i++){A.push_back({a[i],i});freq[a[i]&65535]++;}
  std::sort(A.begin(),A.end(),[](V x,V y){return (x.k&65535)<(y.k&65535);});
  for(auto k:b)ix[(k&65535)+1]++;
  for(I i=0;i<p;i++)ix[i+1]+=ix[i];
  B.resize(b.size());auto pos=ix;
  for(I i=0;i<b.size();i++)B[pos[b[i]&65535]++]={b[i],I(i<<d)};
 }
 I count(int t){I n=0;for(I i=0;i<p;i++){int j=t-int(i);if(j<0)j+=p;n+=freq[i]*(ix[j+1]-ix[j]);}return n;}
 template<class F> void visit(int t,F f){
  for(V x:A){int i=t-int(x.k&65535);if(i<0)i+=p;
   for(I j=ix[i];j<ix[i+1];j++)f(add(x.k,B[j].k,p),x.a|B[j].a);}
 }
 I fourth(I mask){I z=(a[mask&(a.size()-1)]>>48)+(b[mask>>d]>>48);return z>=p?z-p:z;}
};
static Parts *L=nullptr,*R=nullptr;
extern "C" void init(const U*l,const U*r,int g,I p){delete L;delete R;L=new Parts(l,g,p);R=new Parts(r,g,p);}
extern "C" int big(I p,const U*ds,int nd,int lo,int hi,I*out,int cap){
 int count=0;std::vector<U> tab;
 for(int t=lo;t<hi;t++){
  size_t size=2;while(size<2ull*L->count(t))size*=2;
  tab.assign(size,~U(0));I mask=size-1;
  auto id=[p](U k)->I{return I((k>>16)&65535)+p*I((k>>32)&65535);};
  L->visit(t,[&](U k,I a){
   I s=id(k),i=s&mask;while(tab[i]!=~U(0))i=(i+1)&mask;
   tab[i]=(U(s)<<32)|a;
  });
  bool shared=true;
  for(int j=1;j<nd;j++)if((ds[j]&0xffffffffffffULL)!=(ds[0]&0xffffffffffffULL))shared=false;
  for(int j=0;j<(shared?1:nd);j++){
   int u=t-int(ds[j]&65535);if(u<0)u+=p;
   R->visit(u,[&](U k,I b){
    U akey=add(k,ds[j],p);I s=id(akey),i=s&mask;
    for(U x;(x=tab[i])!=~U(0);i=(i+1)&mask)if(I(x>>32)==s){
     I a=I(x),v=L->fourth(a);
     for(int z=j;z<(shared?nd:j+1);z++){
      I vz=(k>>48)+(ds[z]>>48);if(vz>=p)vz-=p;
      if(vz==v){if(count<cap){out[3*count]=z;out[3*count+1]=a;out[3*count+2]=b;}
                if(count<=cap)++count;}
     }
    }
   });
   if(count>cap)return -1;
  }
 }
 return count;
}
extern "C" int small(const U*l,const U*r,int g,I p,const U*ds,int nd,I*out,int cap){
 auto a=subs(l,g,p),b=subs(r,g,p);I mask=2*a.size()-1;
 std::vector<U> keys(mask+1,~U(0)); std::vector<I> vals(mask+1);
 auto hash=[mask](U k){k^=k>>29;k*=0xbf58476d1ce4e5b9ULL;return I(k^(k>>32))&mask;};
 for(I j=0;j<a.size();j++){U k=a[j];I i=hash(k);while(keys[i]!=~U(0))i=(i+1)&mask;keys[i]=k;vals[i]=j;}
 int count=0;
 for(int j=0;j<nd;j++)for(I bm=0;bm<b.size();bm++){
  U k=add(b[bm],ds[j],p);I i=hash(k);
  while(keys[i]!=~U(0)){if(keys[i]==k){if(count>=cap)return -1;
    out[3*count]=j;out[3*count+1]=vals[i];out[3*count+2]=bm;++count;}i=(i+1)&mask;}
 }
 return count;
}
"""
td=TemporaryDirectory()
so=Path(td.name)/"j.so"
subprocess.run(["c++","-x","c++","-","-O3","-std=c++17","-shared","-fPIC","-o",str(so)],
               input=src,text=True,check=True)
lib=C.CDLL(str(so))
P=np.ctypeslib.ndpointer(np.uint64,ndim=1,flags="C_CONTIGUOUS")
O=np.ctypeslib.ndpointer(np.uint32,ndim=2,flags="C_CONTIGUOUS")
I=C.c_int
lib.init.argtypes=[P,P,I,I];lib.init.restype=None
lib.big.argtypes=[I,P,I,I,I,O,I];lib.big.restype=I
lib.small.argtypes=[P,P,I,I,P,I,O,I];lib.small.restype=I
H={}
for p in map(int,primerange(2,n+1)):
    h=p
    while h<=n-3:
        if 2*h>n:H[h]=p
        h*=p
hs=sorted(H,reverse=True)
def pack(v):
    return sum(int(x)<<(16*j) for j,x in enumerate(v))
@lru_cache(maxsize=6)
def data(h):
    p=H[h];r=n-3-h
    if r<p:
        inv=[0,1]
        for j in range(2,r+1):inv.append(-(p//j)*inv[p%j]%p)
        row=[1]
        for j in range(1,r+1):row.append(row[-1]*(j-1-r)*inv[j]%p)
    else:
        a=1;row=[]
        for j in range(r+1):
            row.append((a if j%2==0 else -a)%p);a=a*(r-j)//(j+1)
    arr=np.array(row,np.uint16)
    planes=[int.from_bytes(np.packbits((arr>>j)&1,bitorder="little").tobytes(),"little")
            for j in range(p.bit_length())]
    c=[tuple(row[k-s] if 0<=k-s<=r else 0 for s in range(4)) for k in range(r+4)]
    return c,planes
def sig(mask,planes,p):
    return tuple(sum(((mask>>s)&v).bit_count()<<b for b,v in enumerate(planes))%p
                 for s in range(4))
def alt(w):return 2*((1<<(w//2*2))-1)//3
w=n+1-anchor
parents=[(0,0),(alt(w),alt(w))]
idx=hs.index(anchor)+1
for h in hs[:idx]:
    v=n+1-h; _,planes=data(h);p=H[h]
    L,R=parents[1]
    assert sig(L&((1<<v)-1),planes,p)==sig(R>>(w-v),planes,p)
print("Reconstructed two exhaustive parent masks at",anchor,"width",w,flush=True)
cap=250000
buf=np.empty((cap,3),np.uint32)
last_struct=anchor
while idx<len(hs) and n+1-2*w>24 and monotonic()<deadline:
    j=idx
    if H[hs[j]]!=hs[j] and n+1-hs[j]-w>=5 and j+1<len(hs) and n+1-hs[j+1]-w<=32:
        j+=1
    h=hs[j];p=H[h];W=n+1-h;g=W-w;c,planes=data(h)
    gr=defaultdict(list);la={};rb={}
    for L,R in parents:
        if L not in la:la[L]=sig(L,planes,p)
        if R not in rb:rb[R]=sig(R<<g,planes,p)
        gr[tuple((b-a)%p for a,b in zip(la[L],rb[R]))].append((L,R))
    keys=list(gr);groups=list(gr.values());nd=len(keys)
    if g>32 or (1<<g)*nd>1<<35 or (g>20 and p<1000):
        print("BLOCKED before",h,"gap",g,"groups",nd,flush=True);break
    transform=pack
    if g>20 and nd==2:
        diff=tuple((u-v)%p for u,v in zip(keys[1],keys[0]))
        k=next(i for i,v in enumerate(diff) if v)
        mult=[(s,diff[s]*pow(diff[k],-1,p)%p) for s in range(4) if s!=k]
        def transform(v):
            return pack([(v[s]-a*v[k])%p for s,a in mult]+[v[k]])
    lc,rc,ds=[np.array(list(map(transform,seq)),np.uint64) for seq in (c[w:],c[:g],keys)]
    weak=[(n+1-q,data(q)[1],H[q]) for q in hs[idx:j]]
    limit=p if g>20 else 1
    step=max(1,min(limit,(28_000_000*limit)//((1<<g)*(nd+1))))
    if g>20:lib.init(lc,rc,g,p)
    new=[]
    for t in range(0,limit,step):
        if monotonic()>deadline:break
        ct=(lib.big(p,ds,nd,t,min(t+step,limit),buf,cap) if g>20 else
            lib.small(lc,rc,g,p,ds,nd,buf,cap))
        if ct<0:break
        for group,a,b in buf[:ct].tolist():
            for L,R in groups[group]:
                l=L|(a<<w);r=(R<<g)|b
                if all(sig(l&((1<<v)-1),pl,pp)==sig(r>>(W-v),pl,pp) for v,pl,pp in weak):
                    new.append((l,r))
        if len(new)>cap:break
    else:
        prev=len(parents);w,parents,idx=W,new,j+1
        assert (0,0) in parents
        if len(parents)==2 and (alt(w),alt(w)) in parents:last_struct=h
        if g>=22 or len(parents)!=prev or idx%40==0:
            print("DONE",h,"gap",g,"parents",len(parents),"center",n+1-2*w,flush=True)
        continue
    print("INCOMPLETE",h,"buckets",t,"of",limit,flush=True);break
z=n+1-2*w
print("Last completed",hs[idx-1],"width",w,"parents",len(parents),"center",z,
      "last zero/alternating checkpoint",last_struct,flush=True)
if 0<=z<=24:
    m=n-3;c=1;row=[]
    for k in range(m+1):
        row.append(c if k%2==0 else -c);c=c*(m-k)//(k+1)
    def col(k):return tuple(row[k-s] if 0<=k-s<=m else 0 for s in range(4))
    def plus(x,y):return tuple(a+b for a,b in zip(x,y))
    def subs(start,size):
        a=[(0,)*4]
        for k in range(start,start+size):
            v=col(k);a.extend([plus(x,v) for x in a])
        return a
    half=z//2;tab=defaultdict(list)
    for a,v in enumerate(subs(w,half)):tab[v].append(a)
    B=subs(w+half,z-half);total=hits=0
    for L,R in parents:
        mask=L|(R<<(n+1-w));x=mask;v=(0,)*4
        while x:
            u=x&-x;v=plus(v,col(u.bit_length()-1));x^=u
        for b,y in enumerate(B):
            for a in tab.get(tuple(-s-t for s,t in zip(v,y)),()):
                total+=1
                F=mask|(a<<w)|(b<<(w+half))
                if not F:continue
                supp=[i for i in range(n+1) if F>>i&1]
                hi=[]
                for d in range(n,-1,-1):
                    nd=sum((-1)**(d-k)*comb(d,k) for k in supp if k<=d)
                    hi.append(nd)
                    if nd:break
                assert len(hi)>=5
                print("CERTIFICATE",n,supp,d,hi,flush=True);hits+=1
    print("EXACT COMPLETE",n,"center completions tested",len(parents)<<z,
          "exact zeros",total,"nonconstant hits",hits,flush=True)
td.cleanup()
```
