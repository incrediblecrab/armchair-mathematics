```python
import base64, ctypes as C, itertools, json, shutil, subprocess, tempfile, time, zlib
from pathlib import Path
import numpy as np
from sympy import primerange

work = Path(tempfile.mkdtemp(prefix="sieve8196_"))
print("Workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
using Emit=void(*)(int,W,W);
static W pw[33];
static inline int add(int a,int b,int p){int c=a+b;return c>=p?c-p:c;}
static inline int sub(int a,int b,int p){int c=a-b;return c<0?c+p:c;}

struct Table {
 int g,m,l,p; U L,shift,rm,cut;
 const int *a,*b;
 vector<U> pos,rec,sm;
 Table(int G,int M,int P,const int*A,const int*B):g(G),m(M),l(G-M),p(P),a(A),b(B){
   rm=U(pw[m]); L=1;shift=0;
   while(W(L)*6<rm || W((W(p)*p+L-1)/L)*rm>(W(1)<<32)){L*=2;++shift;}
   pos.assign(L+1,0);rec.resize(rm);
   auto count=[&](int x,int y,U code,U mask){++pos[((U(x*p+y))&(L-1))+1];};
   walk(l,g,0,0,0,0,count);
   for(U j=1;j<=L;++j)pos[j]+=pos[j-1];
   vector<U> cursor(pos);
   auto put=[&](int x,int y,U code,U mask){
      U key=x*p+y;rec[cursor[key&(L-1)]++]=U(W(key>>shift)*rm+code);
   };
   walk(l,g,0,0,0,0,put);
   cut=U(pw[(m+1)/2]);sm.resize(cut);
   for(U j=1;j<cut;++j)sm[j]=(sm[j/3]<<1)|(j%3!=0);
 }
 template<class Fn> inline void walk(int start,int end,int x,int y,U code,U mask,Fn&fn) const {
   if(end==start){fn(x,y,code,mask);return;}
   int i=end-1;
   walk(start,i,x,y,code*3,mask*2,fn);
   walk(start,i,add(x,a[i],p),add(y,b[i],p),code*3+1,mask*2+1,fn);
   walk(start,i,sub(x,a[i],p),sub(y,b[i],p),code*3+2,mask*2+1,fn);
 }
 template<class Fn> void scan(int s,int t,Fn fn) const{
   auto find=[&](int x,int y,U code,U mask){
      U key=sub(s,x,p)*p+sub(t,y,p), bucket=key&(L-1);
      U base=U(W(key>>shift)*rm);
      for(U j=pos[bucket];j<pos[bucket+1];++j){
         U right=rec[j]-base;
         if(right<rm){
            U supp=sm[right%cut]|(sm[right/cut]<<((m+1)/2));
            fn(mask|(supp<<l),W(code)+pw[l]*right);
         }
      }
   };
   walk(0,l,0,0,0,0,find);
 }
};
using Hits=unordered_multimap<U,W>;
extern "C" void solve(int p,int g,int cnt,const int* a,const int* ts,Emit emit){
 pw[0]=1;for(int i=1;i<=32;++i)pw[i]=3*pw[i-1];
 U full=g==32?~U(0):(U(1)<<g)-1;
 int m=(g+1)/2;
 while(m<g && m<14 && pw[m]<pw[g-m]*W(cnt))++m;
 if(g<=10)m=g;
 auto tab=[&](int odd){return Table(g,m,p,a+odd*2*g,a+(odd*2+1)*g);};
 if(g<=26){
    auto E=tab(0),Y=tab(1);
    for(int i=0;i<cnt;++i){
       Hits e;auto t=ts+4*i;
       E.scan(t[0],t[1],[&](U mask,W code){e.emplace(mask,code);});
       if(e.empty())continue;
       Y.scan(t[2],t[3],[&](U mask,W code){
          auto z=e.equal_range(full^mask);
          for(auto j=z.first;j!=z.second;++j)emit(i,j->second,code);
       });
    }
 }else{
    vector<Hits> e(cnt),y(cnt);
    {
       auto E=tab(0);
       for(int i=0;i<cnt;++i) E.scan(ts[4*i],ts[4*i+1],[&](U mask,W code){
          if(__builtin_popcount(mask)<=g/2)e[i].emplace(mask,code);
       });
    }
    {
       auto Y=tab(1);
       for(int i=0;i<cnt;++i) Y.scan(ts[4*i+2],ts[4*i+3],[&](U mask,W code){
          if(__builtin_popcount(mask)<g-g/2){y[i].emplace(mask,code);return;}
          auto z=e[i].equal_range(full^mask);
          for(auto j=z.first;j!=z.second;++j)emit(i,j->second,code);
       });
    }
    vector<Hits>().swap(e);
    {
       auto E=tab(0);
       for(int i=0;i<cnt;++i) E.scan(ts[4*i],ts[4*i+1],[&](U mask,W code){
          if(__builtin_popcount(mask)<=g/2)return;
          auto z=y[i].equal_range(full^mask);
          for(auto j=z.first;j!=z.second;++j)emit(i,code,j->second);
       });
    }
 }
}
'''
(work/"s.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "No native compiler available"
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(work/"s.cpp"),
                "-o",str(work/"s.so")],check=True)
driver = r'''
import base64, ctypes as C, itertools, json, time, zlib
from pathlib import Path
import numpy as np
from sympy import primerange

n=8196
patterns=[(0,0,0,0,0,0),(0,1,1,2,1,1),(1,0,2,2,2,0),(1,2,2,0,0,1)]
stride=[683*i for i in range(6)]
Q=set()
for v in itertools.product(range(2),repeat=5):
    for x in (0,1):
        Q.add(tuple(v[i]+(v[4-i]^x) for i in range(5)))
primes=list(reversed(list(map(int,primerange(4099,8197)))))
cb=C.CFUNCTYPE(None,C.c_int,C.c_uint64,C.c_uint64)
ip=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
native=C.CDLL(str(work/"s.so")).solve
native.argtypes=[C.c_int,C.c_int,C.c_int,ip,ip,cb]
native.restype=None

def test():
    # Exhaustive reference with nonsymmetric coefficients catches digit-order
    # mistakes as well as lost collisions in the bucket representation.
    p,g=11,6
    rng=np.random.default_rng(116)
    a=rng.integers(p,size=(4,g),dtype=np.int32)
    words={}
    pow3=3**np.arange(g)
    for xy in itertools.product(((1,0),(-1,0),(0,1),(0,-1)),repeat=g):
        e,y=np.array(xy).T
        tar=tuple(int(a[j]@(e if j<2 else y))%p for j in range(4))
        code=lambda z:int((z%3)@pow3)
        words.setdefault(tar,[]).append((code(e),code(y)))
    ts=np.array(list(words)[::73],dtype=np.int32)
    got=[[] for _ in ts]
    native(p,g,len(ts),a,ts,cb(lambda i,e,y:got[i].append((e,y))))
    assert all(sorted(v)==sorted(words[tuple(t)]) for v,t in zip(got,ts))
    print("Native join checked against exhaustive six-pair reference.",flush=True)

def rows(p):
    d=n-p
    b=[1]
    for j in range(d):
        b.append(-b[-1]*(d-j)*pow(j+1,-1,p)%p)
    v=np.array(b,dtype=np.int64)
    x=(d-2*np.arange(d+1,dtype=np.int64))%p
    return np.array([v, v*(x*x%p)%p, v*x%p, (v*x%p)*(x*x%p)%p],dtype=np.int32)

def admissible(h,y,mask):
    if len(h)>2048:
        q=tuple(h[2048:2053])
        if not any(z[:len(q)]==q for z in Q):return 0
    if len(h)>=2053:
        if len({((h[2048+i]+y[2048+i]-1)//2)^
                ((h[2052-i]-y[2052-i]+1)//2) for i in range(5)})!=1:return 0
    for a,b in ((2731,2734),(2732,2733)):
        if len(h)>b and (h[a]!=h[b] or y[a]+y[b]!=2):return 0
    if any(h[4096:4098]):return 0
    for j,t in enumerate(patterns):
        if mask>>j&1 and any(k<len(h) and h[k]!=v for k,v in zip(stride,t)):
            mask^=1<<j
    return mask

def extend(front,prev,p):
    start=n-prev+1
    r=rows(p)
    g=prev-p
    a=r[:,start:].copy()
    old=list(front)
    targets=np.empty((len(old),4),dtype=np.int32)
    for i,(h,y) in enumerate(old):
        assert len(h)==len(y)==start
        e=np.frombuffer(h,dtype=np.uint8).astype(np.int32)-1
        z=np.frombuffer(y,dtype=np.uint8).astype(np.int32)-1
        targets[i,:2]=(-r[:2,:start]@e)%p
        targets[i,2:]=(-r[2:,:start]@z)%p
    result=[]
    native(p,g,len(old),a,targets,cb(lambda i,e,y:result.append((i,e,y))))
    def decode(c):
        out=bytearray()
        for j in range(g):
            c,b=divmod(c,3)
            out.append((1,2,0)[b])
        assert c==0
        return bytes(out)
    new={}
    for i,e,y in result:
        pair=old[i]
        hh=pair[0]+decode(e)
        yy=pair[1]+decode(y)
        mask=admissible(hh,yy,front[pair])
        if mask:new[hh,yy]=mask
    return new

def serial(front):
    raw=json.dumps([(h.hex(),y.hex(),mask) for (h,y),mask in front.items()]).encode()
    return base64.b85encode(zlib.compress(raw,9)).decode()

def run(front,last,stop,seconds=215):
    begin=time.monotonic()
    for p in primes[primes.index(last)+1:]:
        gap=last-p
        if p<stop or time.monotonic()-begin>seconds:break
        then=time.monotonic()
        front=extend(front,last,p)
        counts=[sum((v>>j)&1 for v in front.values()) for j in range(4)]
        if gap>=24 or not all(v==1 for v in counts) or p==stop:
            print("p/gap/counts/sec",p,gap,counts,round(time.monotonic()-then,2),flush=True)
        last=p
        if not front:break
    print("Finished through",last,"elapsed",round(time.monotonic()-begin,2),flush=True)
    pack=serial(front)
    (work/"checkpoint").write_text(str(last)+"\n"+pack)
    if len(pack)<=6500:print("Checkpoint",pack,flush=True)
    return front,last
'''
(work/"driver.py").write_text(driver)
exec(driver)
test()
packed='c-o7Oj#e@l1%nbO=_n`}7>>fh2$f=EbreSP&S>5lh2-a*(Xbet@dL^`1_nl>c<|xTyfd12MlsoWCl&y3BXg4'
front={}
for j,items in enumerate(json.loads(zlib.decompress(base64.b85decode(packed)))):
    for h,y in items:
        pair=bytes.fromhex(h),bytes.fromhex(y)
        front[pair]=front.get(pair,0)|(1<<j)
front,last=run(front,7993,7489)
```
