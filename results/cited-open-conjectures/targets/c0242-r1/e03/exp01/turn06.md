```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import defaultdict
import subprocess, ctypes as C
import numpy as np
from sympy import primerange

n, anchor, start_bucket = 8194, 5623, 0
end = monotonic() + 260
powers = {}
for p in map(int, primerange(2, n)):
    h = p
    while h <= n-3:
        if 2*h > n:
            powers[h] = p
        h *= p
hs = sorted((h for h in powers if h < anchor), reverse=True)
h, h2 = hs[:2]
p, q = powers[h], powers[h2]
w, W, V = [n+1-k for k in (anchor,h,h2)]
g, d = W-w, V-W
assert g == 32 and d <= 16
A = 2*((1<<w)-1)//3
parents = [(0,0),(A,A)]
assert w%2 == 0 and A == sum(1<<j for j in range(1,w,2))
print("Joining", anchor, h, h2, "gaps", g, d, "start bucket", start_bucket, flush=True)

def columns(h):
    r=n-3-h; p=powers[h]; a=1; row=[]
    for k in range(r+1):
        row.append((a if k%2==0 else -a)%p)
        a=a*(r-k)//(k+1)
    return [tuple(row[k-s] if 0<=k-s<=r else 0 for s in range(4))
            for k in range(r+4)]

def sig(mask,c,off,p):
    z=[0]*4
    while mask:
        u=mask&-mask
        v=c[off+u.bit_length()-1]
        for j in range(4): z[j]+=v[j]
        mask^=u
    return tuple(x%p for x in z)

E=0x1000100010001
def pack(v): return sum(x<<(16*j) for j,x in enumerate(v))
def add(x,y,p):
    z=x+y
    return z-p*(((z+(32768-p)*E)>>15)&E)
def neg(x,p):
    return pack([(-(x>>(16*j)&65535))%p for j in range(4)])
def offsets(c,off,p):
    return [tuple((a-b)%p for a,b in zip(sig(R,c,off,p),sig(L,c,0,p)))
            for L,R in parents]

c=columns(h)
ds=offsets(c,g,p)
assert ds[0]==(0,)*4
pivot=next((j for j in range(4) if ds[1][j]),3)
others=[j for j in range(4) if j!=pivot]
scale=[ds[1][j]*pow(ds[1][pivot],-1,p)%p if ds[1][pivot] else 0 for j in others]
def shear(v):
    return pack([(v[j]-s*v[pivot])%p for j,s in zip(others,scale)]+[v[pivot]])
assert all(shear(x)&((1<<48)-1)==0 for x in ds)
lc,rc=[np.array([shear(x) for x in z],np.uint64) for z in (c[w:],c[:g])]
delta=ds[1][pivot]
# In the sheared coordinates both parent offsets affect only lane four.
# For each common first-lane bucket, hash lanes two and three once for both
# parents. Recover the fourth left residue exactly on every hash match.
src=r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint64_t; using I=uint32_t;
constexpr U E=0x1000100010001ULL;
inline U add(U x,U y,I p){U z=x+y;return z-p*(((z+(32768-p)*E)>>15)&E);}
struct V{U k;I a;};
struct Parts{
 I p;std::vector<U> a,b;std::vector<V>A,B;std::vector<I>ix,freq;
 Parts(const U*c,I p):p(p),a(65536),b(65536),ix(p+1),freq(p){
  for(int i=0;i<16;i++)for(I j=0;j<(1u<<i);j++){
   a[j+(1u<<i)]=add(a[j],c[i],p);b[j+(1u<<i)]=add(b[j],c[i+16],p);}
  for(I i=0;i<65536;i++){A.push_back({a[i],i});freq[a[i]&65535]++;ix[(b[i]&65535)+1]++;}
  std::sort(A.begin(),A.end(),[](V x,V y){return (x.k&65535)<(y.k&65535);});
  for(I i=0;i<p;i++)ix[i+1]+=ix[i];
  B.resize(65536);auto pos=ix;
  for(I i=0;i<65536;i++)B[pos[b[i]&65535]++]={b[i],I(i<<16)};
 }
 I count(int t){I n=0;for(I i=0;i<p;i++){int j=t-int(i);if(j<0)j+=p;n+=freq[i]*(ix[j+1]-ix[j]);}return n;}
 template<class F> void visit(int t,F f){
  for(V x:A){int i=t-int(x.k&65535);if(i<0)i+=p;
   for(I j=ix[i];j<ix[i+1];j++)f(add(x.k,B[j].k,p),x.a|B[j].a);}
 }
 I fourth(I mask){I z=(a[mask&65535]>>48)+(b[mask>>16]>>48);return z>=p?z-p:z;}
};
static Parts *L,*R;
extern "C" void init(const U*l,const U*r,I p){L=new Parts(l,p);R=new Parts(r,p);}
extern "C" int join(I p,I delta,int lo,int hi,I*out,int cap){
 int count=0;std::vector<U> tab;
 auto emit=[&](I j,I a,I b){if(count<cap){out[3*count]=j;out[3*count+1]=a;out[3*count+2]=b;}if(count<=cap)++count;};
 for(int t=lo;t<hi;t++){
  size_t size=2;while(size<2ull*L->count(t))size*=2;
  tab.assign(size,~U(0));I mask=size-1;
  auto id=[p](U k)->I{return I((k>>16)&65535)+p*I((k>>32)&65535);};
  L->visit(t,[&](U k,I a){
   I s=id(k),i=s&mask;while(tab[i]!=~U(0))i=(i+1)&mask;
   tab[i]=(U(s)<<32)|a;
  });
  R->visit(t,[&](U k,I b){
   I s=id(k),i=s&mask,v=k>>48,vd=v+delta;if(vd>=p)vd-=p;
   for(U x;(x=tab[i])!=~U(0);i=(i+1)&mask)if(I(x>>32)==s){
    I a=I(x),l=L->fourth(a);if(l==v)emit(0,a,b);if(l==vd)emit(1,a,b);
   }
  });
  if(count>cap)return -1;
 }
 return count;
}
"""
td=TemporaryDirectory()
so=Path(td.name)/"j.so"
subprocess.run(["c++","-x","c++","-","-O3","-std=c++17","-shared","-fPIC","-o",str(so)],
               input=src,text=True,check=True)
lib=C.CDLL(str(so))
ptr=np.ctypeslib.ndpointer
lib.init.argtypes=[ptr(np.uint64,ndim=1),ptr(np.uint64,ndim=1),C.c_uint]
lib.init.restype=None
lib.join.argtypes=[C.c_uint,C.c_uint,C.c_int,C.c_int,ptr(np.uint32,ndim=2),C.c_int]
lib.join.restype=C.c_int
lib.init(lc,rc,p)

# Immediately filter each completed bucket by the next shell. This keeps
# the exact checkpoint printable even if the 32-bit shell spans two runs.
cc=columns(h2)
D=list(map(pack,offsets(cc,g+d,q)))
def subs(z):
    out=[0]
    for v in z:out += [add(x,pack(v),q) for x in out]
    return out
def chunks(z):
    return [subs(z[i:i+8]) for i in range(0,len(z),8)]
def lookup(m,ts):
    k=0
    for t in ts:
        k=add(k,t[m&255],q);m>>=8
    return k
lt=chunks(cc[w:W]);rt=chunks(cc[d:d+g])
le=subs(cc[W:]);re=subs(cc[:d])
assert len(le)*len(re) <= 1<<21
ext=defaultdict(list)
for a,x in enumerate(le):
    for b,y in enumerate(re):
        ext[add(x,neg(y,q),q)].append((a,b))
buf=np.empty((40000,3),np.uint32)
counts=[0,0]; kept=[]; t=start_bucket
while t<p and monotonic()<end:
    stop=min(p,t+20)
    ct=lib.join(p,delta,t,stop,buf,len(buf))
    assert 0<=ct<=len(buf)
    for j,a,b in buf[:ct].tolist():
        counts[j]+=1
        key=add(add(D[j],lookup(b,rt),q),neg(lookup(a,lt),q),q)
        for aa,bb in ext.get(key,()):
            kept.append((j,a,b,aa,bb))
    t=stop
    if t%1000==0:
        print("Through bucket",t-1,"matches by parent",counts,"next-shell matches",len(kept),flush=True)
print("EXACT BUCKET RANGE",start_bucket,t,"of",p,"first-shell counts",counts,flush=True)
print("All next-shell matches in that range (parent, left32, right32, left_next, right_next):",kept,flush=True)
if start_bucket==0 and t==p:
    v_alt=2*((1<<V)-1)//3
    survivors=set()
    for j,a,b,aa,bb in kept:
        L,R=parents[j]
        survivors.add((L|(a<<w)|(aa<<W),(((R<<g)|b)<<d)|bb))
    print("BOTH SHELLS COMPLETE",h,h2,"width",V,"center",n+1-2*V,
          "exactly zero and alternating:",survivors=={(0,0),(v_alt,v_alt)},flush=True)
td.cleanup()
```
