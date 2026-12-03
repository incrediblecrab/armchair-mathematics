```python
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd
from time import monotonic
from tempfile import TemporaryDirectory
import subprocess, ctypes as C
import numpy as np

start=monotonic()
W=160
Z=1<<W
@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))
def mul(f,g):
    if len(f)>len(g): f,g=g,f
    if len(f)==1:
        (k,v),=f.items()
        return {k+l:v*w for l,w in g.items()}
    out={}
    for k,v in f.items():
        for l,w in g.items():
            t=k+l
            out[t]=out.get(t,0)+v*w
    return out
@lru_cache(32768)
def digs(p):
    a=[]
    while p:
        a.append(p&(Z-1))
        p>>=W
    return tuple(a)
@cache
def geo(n):
    rows=[]
    for T in triang(0,n-1):
        steps={e:1<<(8*t) for t,e in enumerate(T)}
        def p(a,b): return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1): return {0:Z}
            if b==a+1: return {0:1}
            if (a,b) in steps: return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f=mul(p(a,c),p(b,d))
            for k,v in mul(p(a,d),p(b,c)).items(): f[k]=f.get(k,0)+v
            return {k-steps[c,d]:v for k,v in f.items()}
        A=[p(0,i) for i in range(1,n-1)]
        B=[p(i,n-1) for i in range(1,n-1)]
        rows.extend((T,i+1,j+1,(A[i],B[i],A[j],B[j])) for i,j in combinations(range(n-2),2))
        arc.cache_clear()
    return rows
def lc(p):
    a=digs(p)
    return all(a[next(i for i,v in enumerate(a) if v):]) and all(y*y>=x*z for x,y,z in zip(a,a[1:],a[2:]))
@lru_cache(131072)
def reduce_row(row):
    t=min(((v&-v).bit_length()-1)//W for v in row if v)
    row=tuple(v>>(W*t) for v in row)
    ds=tuple(gcd(*digs(v)) for v in row)
    g=gcd(*ds)
    if g!=1: row=tuple(v//g for v in row)
    prim={v//d for v,d in zip(row,(x//g for x in ds)) if v}
    if len(prim)==1 and lc(next(iter(prim))):
        return tuple(d//g for d in ds)
    while True:
        new=tuple(divmod(v,Z+1) for v in row)
        if any(rem for q,rem in new) or any(c>=Z//2 for q,_ in new for c in digs(q)): break
        row=tuple(q for q,_ in new)
    return row

def records(n,r,s):
    out=[{},{}]
    for T,i,j,(a,b,c,d) in geo(n):
        def product(fs):
            f={0:1}
            for p in sorted(fs,key=len): f=mul(f,p)
            return f
        u,v=min(r,2),min(s,2)
        base=product([b]*(r-u)+[d]*(s-v))
        for H in (1,2):
            polys=[mul(base,product([a]*h+[b]*(u-h)+[c]*(H-h)+[d]*(v-H+h)))
                   for h in range(max(0,H-s),min(r,H)+1)]
            bucket=out[H-1]
            for k in set().union(*polys):
                raw=tuple(f.get(k,0) for f in polys)
                key=reduce_row(raw)
                bucket[key]=bucket.get(key,0)+1
    return out

native=r'''
#include <cstdint>
#include <vector>
#include <map>
#include <algorithm>
#include <cassert>
using U=uint64_t; using V=__uint128_t; using S=__int128_t;
struct Row { U c[3][18]={}; int lo[3],hi[3]; U count; };
struct Sign { unsigned pos,neg,mask; bool wide;
bool operator<(const Sign& b)const{
return std::tie(pos,neg,mask,wide)<std::tie(b.pos,b.neg,b.mask,b.wide);}};
using Groups=std::map<Sign,std::vector<int>>;
Groups prep(std::vector<Row>& out,const U*a,const U*ct,int n,int m,bool left){
Groups g;
for(int i=0;i<n;++i){
 auto &r=out[i]; r.count=ct[i]; Sign s{};
 for(int h=0;h<m;++h){
  r.lo[h]=18;r.hi[h]=-1;
  for(int j=0;j<18;++j)if((r.c[h][j]=a[(i*m+h)*18+j])){
   r.lo[h]=std::min(j,r.lo[h]);r.hi[h]=j;s.mask|=1u<<h;}
 }
 auto val=[&](int h,int t)->U{return (unsigned)t<18?r.c[h][t]:0;};
 for(int h=0;h<m;++h)for(int j=0;j<m;++j)if((s.mask>>h&1)&&(s.mask>>j&1)){
  int b=left?j*m+h:h*m+j;
  for(int k=0;k<=18;++k){
   int t0=std::max(r.lo[h],r.lo[j]-k),t1=std::min(r.hi[h]+1,r.hi[j]+1-k);
   for(int t=t0;t<=t1;++t){
    S v=S(val(h,t))*val(j,t+k-1)-S(val(h,t-1))*val(j,t+k);
    if(k<2){unsigned bit=1u<<(b+k*m*m);
     if(v<0)s.neg|=bit; if(v>0)s.pos|=bit;}
    else if(v<0)s.wide=true;
   }
  }
 }
 g[s].push_back(i);
}
return g;
}
extern "C" int check(const U*a,const U*b,const U*ac,const U*bc,int na,int nb,int m,U*out){
 std::vector<Row>L(na),R(nb);
 auto A=prep(L,a,ac,na,m,true),B=prep(R,b,bc,nb,m,false);
 for(auto &ag:A)for(auto &bg:B){
  auto u=ag.first,v=bg.first;
  if(!(u.mask&v.mask))continue;
  U ca=0,cb=0;
  for(int i:ag.second)ca+=ac[i]; for(int i:bg.second)cb+=bc[i];
  out[0]+=ca*cb; if(__builtin_popcount(u.mask&v.mask)>1)out[1]+=ca*cb;
  if(!u.wide&&!v.wide&&!(u.neg&v.pos)&&!(u.pos&v.neg))continue;
  out[2]+=U(ag.second.size())*bg.second.size();
  for(int i:ag.second){auto &l=L[i];
   for(int j:bg.second){auto &r=R[j]; U p[36]={};
    int lo=36,hi=-1;
    for(int h=0;h<m;++h)if((u.mask&v.mask)>>h&1){
     int x=l.lo[h],y=l.hi[h],z=r.lo[h],w=r.hi[h];
     lo=std::min(lo,x+z);hi=std::max(hi,y+w);
     for(int k=x;k<=y;++k){U c=l.c[h][k];
      for(int t=z;t<=w;++t)p[k+t]+=c*r.c[h][t];}
    }
    for(int t=lo+1;t<hi;++t)if(!p[t]||V(p[t])*p[t]<V(p[t-1])*p[t+1]){
     out[3]=i;out[4]=j;out[5]=t;return 1;}
   }
  }
 }
 return 0;
}
'''
tmp=TemporaryDirectory()
so=tmp.name+"/sep.so"
subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-shared","-fPIC","-o",so],input=native.encode(),check=True)
lib=C.CDLL(so)
ptr=C.POINTER(C.c_uint64)
lib.check.argtypes=[ptr]*4+[C.c_int]*3+[ptr]
def pp(x): return x.ctypes.data_as(ptr)
def pack(D,w,rev):
    m=len(w)
    a=np.zeros((len(D),m,18),np.uint64)
    ct=np.fromiter(D.values(),dtype=np.uint64,count=len(D))
    bound=0
    supports=set()
    for i,row in enumerate(D):
        sig=[]
        total=0
        for h,p in enumerate(reversed(row) if rev else row):
            v=digs(p)
            a[i,h,:len(v)]=[w[h]*x for x in v]
            total+=w[h]*sum(v)
            sig.append(sum(1<<j for j,x in enumerate(v) if x))
        supports.add(tuple(sig))
        bound=max(bound,total)
    return a,ct,supports,bound
@cache
def conv(x,y):
    out=0
    while x:
        b=x&-x
        out|=y<<(b.bit_length()-1)
        x-=b
    return out
def run(r,s):
    L=records(6,r,s)
    R=records(8,s,r)
    for H,(l,d) in enumerate(zip(L,R),1):
        w=[comb(r,h)*comb(s,H-h) for h in range(max(0,H-s),min(r,H)+1)]
        a,ac,X,ab=pack(l,w,False)
        b,bc,Y,bb=pack(d,[1]*len(w),True)
        assert ab*bb<1<<64 and max(ab,bb)<1<<63
        assert sum(map(int,ac))*sum(map(int,bc))<1<<64
        for x in X:
            for y in Y:
                g=0
                for i,j in zip(x,y):g|=conv(i,j)
                assert not (g&(g+(g&-g))),("reduced gap",r,s,H,x,y)
        out=np.zeros(6,np.uint64)
        status=lib.check(pp(a),pp(b),pp(ac),pp(bc),len(a),len(b),len(w),pp(out))
        if status:
            row1=list(l)[int(out[3])];row2=list(d)[int(out[4])]
            print("REDUCED FAILURE (needs original slice)",r,s,H,list(map(digs,row1)),list(map(digs,row2)),out,flush=True)
            raise SystemExit
        print("A9 r,s,H",r,s,H,"raw,mixed,explicit fallback pairs",*map(int,out[:3]),
              "reduced rows",len(a),len(b),"elapsed",round(monotonic()-start,1),flush=True)

for m in (7,8):
    for r,s in [(a,m) for a in range(1,m+1)]+[(m,a) for a in range(1,m)]:
        if monotonic()-start>215:break
        run(r,s)
    else:continue
    break
tmp.cleanup()
```
