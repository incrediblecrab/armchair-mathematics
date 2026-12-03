```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
import ctypes as ct
import subprocess, shutil
import numpy as np
from sympy import primerange

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
struct E {int x,y,u,v;};
struct Link {int u,v,code,next;};
inline int rd(int a,int p){return a<0?a+p:(a>=p?a-p:a);}
struct Solver {
 int p,q,g,s,h;
 vector<E> A,B,C,D;
 vector<vector<int>> bb,dd;
 vector<int> head,nxt;
 vector<uint64_t> ok;
 vector<E> block(const int*w,int k,int l){
   vector<E>a(1,E{0,0,0,0});
   for(;l--;k++){
     int z=a.size(); a.resize(z*3); const int*c=w+4*k;
     for(int i=0;i<z;i++){
       E e=a[i];
       a[i+z]={rd(e.x+c[0],p),rd(e.y+c[1],p),rd(e.u+c[2],q),rd(e.v+c[3],q)};
       a[i+2*z]={rd(e.x-c[0],p),rd(e.y-c[1],p),rd(e.u-c[2],q),rd(e.v-c[3],q)};
     }
   }
   return a;
 }
 void tail(const int*w,int l,int u,int v){
   if(!l){unsigned k=u*q+v; ok[k>>6]|=uint64_t(1)<<(k&63);return;}
   tail(w+4,l-1,u,v);
   tail(w+4,l-1,rd(u+w[2],q),rd(v+w[3],q));
   tail(w+4,l-1,rd(u-w[2],q),rd(v-w[3],q));
 }
 bool accept(int u,int v)const {
   unsigned k=u*q+v; return (ok[k>>6]>>(k&63))&1;
 }
 unsigned hash(int x,int y)const {
   uint32_t z=x*p+y; z^=z>>16;z*=0x7feb352dU;z^=z>>15;
   return z&(head.size()-1);
 }
 Solver(int pp,int qq,int gg,int ss,const int*w):p(pp),q(qq),g(gg),s(ss),h(g/2){
   ok.resize((q*q+63)/64);tail(w+4*g,s,0,0);
   if(g<=24){
     A=block(w,0,h); C=block(w,h,g-h);
     unsigned sz=1;while(sz<2*A.size())sz*=2;
     head.assign(sz,-1);nxt.resize(A.size());
     for(int i=0;i<(int)A.size();i++){
       unsigned b=hash(A[i].x,A[i].y);nxt[i]=head[b];head[b]=i;
     }
   }else{
     int a=h/2,c=(g-h)/2;
     A=block(w,0,a);B=block(w,a,h-a);C=block(w,h,c);D=block(w,h+c,g-h-c);
     bb.resize(p);dd.resize(p);
     for(int j=0;j<(int)B.size();j++)bb[B[j].x].push_back(j);
     for(int j=0;j<(int)D.size();j++)dd[D[j].x].push_back(j);
   }
 }
 int solve(int x,int y,int u,int v,uint64_t*out,int cap){
   int cnt=0;
   if(g<=24){
     for(int j=0;j<(int)C.size();j++){
       E c=C[j];int xx=rd(x-c.x,p),yy=rd(y-c.y,p);
       for(int i=head[hash(xx,yy)];i!=-1;i=nxt[i]){
         E a=A[i];if(a.x!=xx||a.y!=yy)continue;
         if(accept(rd(rd(u-c.u,q)-a.u,q),rd(rd(v-c.v,q)-a.v,q))){
           if(cnt==cap)return -1;
           out[cnt++]=i+uint64_t(A.size())*j;
         }
       }
     }
   }else{
     vector<int> hd(p);vector<Link> links;
     uint64_t factor=A.size()*uint64_t(B.size());
     for(int t=0;t<p;t++){
       fill(hd.begin(),hd.end(),-1);links.clear();
       for(int i=0;i<(int)A.size();i++){
         E a=A[i];
         for(int j:bb[rd(t-a.x,p)]){
           E b=B[j];int yy=rd(a.y+b.y,p),id=links.size();
           links.push_back({rd(a.u+b.u,q),rd(a.v+b.v,q),i+int(A.size())*j,hd[yy]});
           hd[yy]=id;
         }
       }
       int want=rd(x-t,p);
       for(int i=0;i<(int)C.size();i++){
         E c=C[i];
         for(int j:dd[rd(want-c.x,p)]){
           E d=D[j];
           int yy=rd(y-rd(c.y+d.y,p),p),uu=rd(u-rd(c.u+d.u,q),q),vv=rd(v-rd(c.v+d.v,q),q);
           for(int z=hd[yy];z!=-1;z=links[z].next){
             const Link &a=links[z];
             if(accept(rd(uu-a.u,q),rd(vv-a.v,q))){
               if(cnt==cap)return -1;
               out[cnt++]=a.code+factor*(i+C.size()*uint64_t(j));
             }
           }
         }
       }
     }
   }
   return cnt;
 }
};
extern "C" void* init(int p,int q,int g,int s,const int*w){return new Solver(p,q,g,s,w);}
extern "C" int get(void*z,int x,int y,int u,int v,uint64_t*out,int cap){
 return ((Solver*)z)->solve(x,y,u,v,out,cap);
}
extern "C" void drop(void*z){delete (Solver*)z;}
'''
n=8199
mid=n//2
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def setup():
    rules=[]
    for m,p in [(12,683),(7,1171),(2,4099),(9,911)]:
        vals=[0]
        for j in range(m+1):
            c=(-1)**j*comb(m,j)
            vals += [s+c for s in vals]
        good=[i for i,s in enumerate(vals) if s%p==0]
        print("stride",p,"shifts",n-m*p+1,"allowed per shift",len(good),
              "sums",sorted(Counter(vals[i] for i in good).items()))
        for h in range(n-m*p+1):
            loc=[h+j*p for j in range(m+1)]
            def fold(mask):
                l=r=0
                for j in bits(mask):
                    k=loc[j]
                    if k<=mid:l|=1<<k
                    else:r|=1<<(n-k)
                return l,r
            a,b=fold((1<<(m+1))-1)
            rules.append((a,b,[fold(i) for i in good]))
    zl,zr=1,0
    while True:
        old=zl,zr
        for i,(a,b,opts) in enumerate(rules):
            opts=[(l,r) for l,r in opts if not(l&zl or r&zr)]
            assert (0,0) in opts
            l=r=0
            for x,y in opts:l|=x;r|=y
            zl|=a&~l;zr|=b&~r
            rules[i]=a,b,opts
        if old==(zl,zr):return rules,zl,zr

coef=[1]
for k in range(mid):coef.append(-coef[-1]*(n-k)//(k+1))
def rows(k,p):
    c=coef[k]%p
    t=(n-2*k)%p
    return tuple(c*pow(t,r,p)%p for r in range(4))

@lru_cache(maxsize=90000)
def decode(c):
    s=x=0;i=1
    while c:
        c,v=divmod(c,3)
        if v:s|=i
        if v==1:x|=i
        i<<=1
    return s,x

class Truncated(Exception):pass

def stage(p,d,q,e,prev,front):
    free=[k for k in range(prev+1,d+1) if not ((zl&zr)>>k)&1]
    tail=[k for k in range(d+1,e+1) if not ((zl&zr)>>k)&1]
    g=len(free)
    if g<20 or len(tail)>14:q,tail=1,[]
    if g>32:raise Truncated(("gap",g))
    mods=(p,p,q,q)
    wp=[rows(k,p) for k in free]+[(0,)*4]*len(tail)
    wq=[rows(k,q) for k in free+tail]
    base=[sum(z[i] for z in w) for w in (wp,wq) for i in (1,3)]
    def mk(i):
        w=np.array([[a[i],a[i+2],b[i],b[i+2]] for a,b in zip(wp,wq)],dtype=np.int32)
        return lib.init(p,q,g,len(tail),w.ctypes.data)
    obj=[mk(0),mk(1)]
    @lru_cache(maxsize=24)
    def table(i,t):
        if monotonic()>deadline:raise Truncated("time")
        out=np.empty(350000,dtype=np.uint64)
        cnt=lib.get(obj[i],*t,out.ctypes.data,len(out))
        if cnt<0:raise Truncated(("side cap",i,p,q,g,len(tail),t))
        if i:return [decode(int(c)) for c in out[:cnt]]
        by=defaultdict(list)
        for c in out[:cnt]:
            s,x=decode(int(c))
            by[s].append(x)
        return by
    @lru_cache(maxsize=10000)
    def old(k):return rows(k,p)+rows(k,q)
    @lru_cache(maxsize=10000)
    def sums(x):
        a=[0]*8
        for k in bits(x):
            z=old(k)
            for i in range(8):a[i]+=z[i]
        return a
    @lru_cache(maxsize=30000)
    def lift(x):return sum(1<<free[i] for i in bits(x))
    assigned=(1<<(d+1))-1
    tests=[]
    for a,b,opts in rules:
        a&=assigned;b&=assigned
        allowed={(l&a,r&b) for l,r in opts}
        if len(allowed)<1<<(a.bit_count()+b.bit_count()):tests.append((a,b,allowed))
    nxt=[]
    try:
        for L,R in front:
            if monotonic()>deadline:raise Truncated("time")
            l,r=sums(L),sums(R)
            yy=table(0,tuple((r[j]-l[j])%m for j,m in zip((0,2,4,6),mods)))
            xx=table(1,tuple((-l[j]-r[j]-v)%m for j,m,v in zip((1,3,5,7),mods,base)))
            for sx,px in xx:
                sy=((1<<g)-1)^sx
                for py in yy.get(sy,()):
                    nl=L|lift(px|py);nr=R|lift(px|(sy^py))
                    if nl&zl or nr&zr:continue
                    if all((nl&a,nr&b) in good for a,b,good in tests):
                        nxt.append((nl,nr))
                        if len(nxt)>60000:raise Truncated("frontier cap")
        assert (0,0) in nxt
        return nxt
    finally:
        for z in obj:lib.drop(z)
        table.cache_clear();old.cache_clear();sums.cache_clear();lift.cache_clear()

with TemporaryDirectory(prefix="degree8199-") as tmp:
    path=Path(tmp)
    (path/"s.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fPIC","-shared",str(path/"s.cpp"),"-o",str(path/"s.so")],check=True)
    lib=ct.CDLL(str(path/"s.so"))
    I=ct.c_int;P=ct.c_void_p
    lib.init.argtypes=[I,I,I,I,P];lib.init.restype=P
    lib.get.argtypes=[P,I,I,I,I,P,I];lib.get.restype=I
    lib.drop.argtypes=[P];lib.drop.restype=None
    rules,zl,zr=setup()
    print("forced zeros",sorted([*bits(zl),*(n-k for k in bits(zr))]),flush=True)
    stages=[(int(p),n-int(p)) for p in reversed(list(primerange(mid+1,n+1)))]
    stages.append((10007,mid))  # Full half-profile modulo an independent prime.
    front=[(0,0)];prev=-1;peak=1;anchor=-1
    deadline=monotonic()+240
    for ix,(p,d) in enumerate(stages):
        q,e=stages[ix+1] if ix+1<len(stages) else (1,d)
        try:
            nxt=stage(p,d,q,e,prev,front)
        except Truncated as err:
            print("TRUNCATED before",p,"reason",err,"last complete d",prev,
                  "count",len(front),"last zero-only d",anchor,"peak",peak,flush=True)
            if len(front)<=8:
                print("boundary supports",[(list(bits(l)),list(bits(r))) for l,r in front])
            break
        if d-prev>=24 or len(nxt)>1 or ix%50==0:
            print("stage",p,"d",d,"gap",d-prev,"joined",len(nxt),flush=True)
        prev,front=d,nxt
        if front==[(0,0)]:anchor=d
        peak=max(peak,len(front))
    else:
        N=n-3
        row=[1]
        for j in range(N):row.append(-row[-1]*(N-j)//(j+1))
        count=hits=0
        for l,r in front:
            support=sorted([*bits(l),*(n-k for k in bits(r))])
            S=tuple(sum(row[k-h] for k in support if h<=k<=h+N) for h in range(4))
            if support:
                count+=1
                if S==(0,0,0,0):
                    hits+=1
                    print("COUNTEREXAMPLE",support,"differences",S)
            else:print("empty support differences",S)
        print("EXHAUSTED stages",len(stages),"peak",peak,"final profiles",len(front),
              "nonconstant checked",count,"counterexamples",hits)
```
