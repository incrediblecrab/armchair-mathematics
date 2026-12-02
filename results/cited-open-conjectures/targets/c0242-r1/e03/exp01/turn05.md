```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from collections import defaultdict
from functools import lru_cache
import ctypes as C
import subprocess
import numpy as np
from sympy import primerange

n, anchor = 8194, 6947
deadline = monotonic() + 260
src = r"""
#include <algorithm>
#include <vector>
#include <cstdint>
using U=uint64_t; using I=uint32_t;
constexpr U E=0x1000100010001ULL;
inline U add(U x,U y,I p){U z=x+y; return z-p*(((z+(32768-p)*E)>>15)&E);}
inline U hashkey(U x){x^=x>>29; x*=0xbf58476d1ce4e5b9ULL; return x^(x>>32);}
std::vector<U> subs(const U*c,int g,I p){
 std::vector<U> v(size_t(1)<<g);
 for(int i=0;i<g;++i) for(I j=0;j<(1u<<i);++j) v[(1u<<i)+j]=add(v[j],c[i],p);
 return v;
}
struct Map{
 std::vector<U> key;std::vector<I> val; size_t m;
 Map(size_t n){size_t s=2;while(s<2*n)s*=2;m=s-1;key.resize(s);val.resize(s);}
 void clear(){std::fill(key.begin(),key.end(),~U(0));}
 void put(U k,I x){size_t i=hashkey(k)&m;while(key[i]!=~U(0))i=(i+1)&m;key[i]=k;val[i]=x;}
 template<class F> void get(U k,F f){size_t i=hashkey(k)&m;while(key[i]!=~U(0)){if(key[i]==k)f(val[i]);i=(i+1)&m;}}
};
struct V{U k;I a;};
struct Parts{
 int d;I p;std::vector<V>A,B;std::vector<I>ix;size_t bound;
 Parts(const U*c,int g,I prime):d(g/2),p(prime),ix(p+1){
  auto a=subs(c,d,p),b=subs(c+d,g-d,p);
  for(I i=0;i<a.size();i++)A.push_back({a[i],i});
  std::sort(A.begin(),A.end(),[](V x,V y){return (x.k&65535)<(y.k&65535);});
  for(auto k:b)++ix[(k&65535)+1];
  bound=A.size()*size_t(*std::max_element(ix.begin(),ix.end()));
  for(I i=0;i<p;i++)ix[i+1]+=ix[i];
  auto v=ix;B.resize(b.size());for(I i=0;i<b.size();i++)B[v[b[i]&65535]++]={b[i],I(i<<d)};
 }
 template<class F> void visit(int t,F f){
  for(V x:A){int a=t-int(x.k&65535);if(a<0)a+=p;
   for(I j=ix[a];j<ix[a+1];j++) f(add(x.k,B[j].k,p),x.a|B[j].a);}
 }
};
extern "C" int join(int g,I p,const U*l,const U*r,const U*ds,int nd,int lo,int hi,I*out,int cap){
 int count=0;
 auto emit=[&](I j,I a,I b){if(count<cap){out[3*count]=j;out[3*count+1]=a;out[3*count+2]=b;}if(count<=cap)count++;};
 if(g<=20){
  auto A=subs(l,g,p),B=subs(r,g,p);Map map(A.size());map.clear();
  for(I a=0;a<A.size();a++)map.put(A[a],a);
  for(int j=0;j<nd;j++) for(I b=0;b<B.size();b++){
   map.get(add(B[b],ds[j],p),[&](I a){emit(j,a,b);});if(count>cap)return -1;}
 }else{
  Parts A(l,g,p),B(r,g,p);Map map(A.bound);
  for(int t=lo;t<hi;t++){
   map.clear();A.visit(t,[&](U k,I a){map.put(k,a);});
   for(int j=0;j<nd;j++){int u=t-int(ds[j]&65535);if(u<0)u+=p;
    B.visit(u,[&](U k,I b){map.get(add(k,ds[j],p),[&](I a){emit(j,a,b);});});
    if(count>cap)return -1;}
  }
 }
 return count;
}
"""
td = TemporaryDirectory()
so = Path(td.name)/"shell.so"
subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-shared","-fPIC","-o",str(so)],
               input=src,text=True,check=True)
join=C.CDLL(str(so)).join
ptr=np.ctypeslib.ndpointer
join.argtypes=[C.c_int,C.c_uint,*([ptr(np.uint64,ndim=1,flags="C_CONTIGUOUS")]*3),
               C.c_int,C.c_int,C.c_int,ptr(np.uint32,ndim=2,flags="C_CONTIGUOUS"),C.c_int]
join.restype=C.c_int
cap=180000
buf=np.empty((cap,3),np.uint32)
H={}
for p in map(int,primerange(2,n+1)):
    h=p
    while h<=n-3:
        if 2*h>n:H[h]=p
        h*=p
hs=sorted(H,reverse=True)
E=0x1000100010001
def add(x,y,p):
    z=x+y
    return z-p*(((z+(32768-p)*E)>>15)&E)
def neg(x,p):
    return sum(((-(x>>(16*s)&65535))%p)<<(16*s) for s in range(4))
@lru_cache(maxsize=8)
def cols(h):
    p=H[h]; r=n-3-h; c=1; row=[]
    for j in range(r+1):
        row.append((c if j%2==0 else -c)%p)
        c=c*(r-j)//(j+1)
    return [sum(row[j-s]<<(16*s) for s in range(4) if 0<=j-s<=r)
            for j in range(r+4)]
def sig(mask,c,off,p):
    z=0
    while mask:
        u=mask&-mask
        z=add(z,c[off+u.bit_length()-1],p)
        mask^=u
    return z
def alt(w):
    return ((1<<w)-1)//3*2 if not w%2 else alt(w-1)
def extendable_patterns(w):
    return {(0,0),(alt(w),alt(w))}
w=n+1-anchor
parents=sorted(extendable_patterns(w))
# The previous complete shell had exactly two survivors. Identify both
# independently against every previous congruence, not by guessing a checkpoint.
idx=hs.index(anchor)+1
for h in hs[:idx]:
    v=n+1-h;c=cols(h);p=H[h]
    for L,R in parents:
        assert sig(L&((1<<v)-1),c,0,p)==sig(R>>(w-v),c,0,p)
print("Reconstructed both previous survivors through",anchor,flush=True)
last_struct=anchor
finished=False
while idx<len(hs) and n+1-2*w>24:
    j=idx
    if H[hs[j]]!=hs[j] and n+1-hs[j]-w>=5 and j+1<len(hs) and n+1-hs[j+1]-w<=32:
        j+=1
    h=hs[j];p=H[h];W=n+1-h;g=W-w;c=cols(h)
    if g>32 or (g>20 and p<1000):
        print("BLOCKED",h,"gap",g,flush=True);break
    grouped=defaultdict(list);la={};rb={}
    for L,R in parents:
        if L not in la:la[L]=sig(L,c,0,p)
        if R not in rb:rb[R]=sig(R,c,g,p)
        grouped[add(rb[R],neg(la[L],p),p)].append((L,R))
    keys=list(grouped); groups=list(grouped.values())
    args=[np.asarray(z,np.uint64) for z in (c[w:],c[:g],keys)]
    if len(keys)*(1<<g)>1<<35:
        print("BLOCKED",h,len(keys),"offsets, gap",g,flush=True);break
    weak=[(n+1-q,cols(q),H[q]) for q in hs[idx:j]]
    limit=1 if g<=20 else p
    step=limit if g<=20 else max(4,min(1024,(15_000_000*p)//((1<<g)*(1+len(keys)))))
    new=[]
    for t in range(0,limit,step):
        if monotonic()>deadline: break
        ct=join(g,p,*args,len(keys),t,min(limit,t+step),buf,cap)
        if ct<0:break
        for group,a,b in buf[:ct].tolist():
            for L,R in groups[group]:
                l=L|(a<<w);r=(R<<g)|b
                if all(sig(l&((1<<v)-1),cc,0,pp)==sig(r>>(W-v),cc,0,pp)
                       for v,cc,pp in weak):
                    new.append((l,r))
        if len(new)>cap:break
    else:
        prev=len(parents); w,parents,idx=W,new,j+1
        structured=(len(parents)==2 and set(parents)==extendable_patterns(w))
        if structured:last_struct=h
        if g>=22 or len(parents)!=prev or idx%40==0:
            print("DONE",h,"gap",g,"parents",len(parents),"center",n+1-2*w,flush=True)
        continue
    print("INCOMPLETE",h,"buckets",t,"of",limit,"last complete",hs[idx-1],
          "parents",len(parents),"center",n+1-2*w,flush=True)
    break
print("Last all-zero/alternating checkpoint:",last_struct,"last completed:",hs[idx-1],
      "parents:",len(parents),"center:",n+1-2*w,flush=True)
if n+1-2*w<=24:
    from math import comb
    m=n-3; z=n+1-2*w; c=1; row=[]
    for k in range(m+1):
        row.append(c if k%2==0 else -c);c=c*(m-k)//(k+1)
    def col(k): return tuple(row[k-s] if 0<=k-s<=m else 0 for s in range(4))
    def plus(x,y): return tuple(a+b for a,b in zip(x,y))
    def subs(start,size):
        a=[(0,)*4]
        for k in range(start,start+size):
            v=col(k);a.extend([plus(x,v) for x in a])
        return a
    half=z//2;tab=defaultdict(list)
    for a,v in enumerate(subs(w,half)):tab[v].append(a)
    B=subs(w+half,z-half);hits=0
    for L,R in parents:
        msk=L|(R<<(n+1-w));x=msk;v=(0,)*4
        while x:
            u=x&-x;v=plus(v,col(u.bit_length()-1));x^=u
        for b,y in enumerate(B):
            for a in tab.get(tuple(-s-t for s,t in zip(v,y)),()):
                F=msk|(a<<w)|(b<<(w+half))
                if not F:continue
                supp=[i for i in range(n+1) if F>>i&1]
                hi=[]
                for d in range(n,-1,-1):
                    nd=sum((-1)**(d-k)*comb(d,k) for k in supp if k<=d)
                    hi.append(nd)
                    if nd:break
                assert len(hi)>=5
                print("CERTIFICATE",n,supp,d,hi,flush=True);hits+=1
    print("EXACT COMPLETE",n,"nonconstant hits",hits,flush=True)
td.cleanup()
```
