```python
import base64, ctypes as C, itertools, json, shutil, subprocess, tempfile, time, zlib
from pathlib import Path
import numpy as np
from sympy import primerange

n = 8196
packed = 'c-o7ORx%g`qhJ(_f>AJ_KuJeI$-r<Fj>1tm3P<5ULSR{J7#j-!u8$a`'
front = [(bytes.fromhex(h), bytes.fromhex(y))
         for h,y,mask in json.loads(zlib.decompress(base64.b85decode(packed)))
         if mask == 1]
assert front == [(bytes(708), bytes([1])*708)]
last = 7489

# Use the tested join from turn 2 if its private workspace persisted.
# The fallback implements the same complete signed-ternary meet-in-the-middle.
libpath = Path("/tmp/sieve8196_9tgsdflf/s.so")
tmp = tempfile.TemporaryDirectory(prefix="stride8196_")
if not libpath.is_file():
    src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <unordered_map>
using namespace std;
using U=uint32_t; using W=uint64_t;
using CB=void(*)(int,W,W);
static W power3[33];
static int add(int x,int a,int p){return x+a>=p?x+a-p:x+a;}
static int sub(int x,int a,int p){return x<a?x-a+p:x-a;}
struct T {
 int p,g,l,m,shift; U buckets,rm,cut;
 const int *a,*b;
 vector<U> pos,rec,sm;
 template<class F> void walk(int lo,int hi,int x,int y,U code,U mask,F& f)const{
   if(lo==hi){f(x,y,code,mask);return;}
   int i=hi-1;
   walk(lo,i,x,y,3*code,2*mask,f);
   walk(lo,i,add(x,a[i],p),add(y,b[i],p),3*code+1,2*mask+1,f);
   walk(lo,i,sub(x,a[i],p),sub(y,b[i],p),3*code+2,2*mask+1,f);
 }
 T(int P,int G,int M,const int*A,const int*B):p(P),g(G),l(G-M),m(M),a(A),b(B){
   rm=power3[m];buckets=1;shift=0;
   while(W(buckets)*6<rm || ((W(p)*p+buckets-1)/buckets)*rm>(W(1)<<32)){
     buckets*=2;++shift;
   }
   pos.resize(buckets+1);rec.resize(rm);
   auto count=[&](int x,int y,U,U){++pos[((x*p+y)&(buckets-1))+1];};
   walk(l,g,0,0,0,0,count);
   for(U i=1;i<=buckets;++i)pos[i]+=pos[i-1];
   auto cursor=pos;
   auto put=[&](int x,int y,U code,U){
     U key=x*p+y;rec[cursor[key&(buckets-1)]++]=(key>>shift)*W(rm)+code;
   };
   walk(l,g,0,0,0,0,put);
   cut=power3[(m+1)/2];sm.resize(cut);
   for(U j=1;j<cut;++j)sm[j]=(sm[j/3]<<1)|(j%3!=0);
 }
 template<class F> void scan(int s,int t,F f)const{
   auto find=[&](int x,int y,U code,U mask){
     U key=sub(s,x,p)*p+sub(t,y,p), h=key&(buckets-1);
     U base=W(key>>shift)*rm;
     for(U j=pos[h];j<pos[h+1];++j){
       U r=rec[j]-base;
       if(r<rm){
         U supp=sm[r%cut]|(sm[r/cut]<<((m+1)/2));
         f(mask|(supp<<l),W(code)+power3[l]*r);
       }
     }
   };
   walk(0,l,0,0,0,0,find);
 }
};
using Hits=unordered_multimap<U,W>;
extern "C" void solve(int p,int g,int cnt,const int*a,const int*tar,CB emit){
 power3[0]=1;for(int j=1;j<=32;++j)power3[j]=3*power3[j-1];
 int m=(g+1)/2;
 while(m<g && m<14 && power3[m]<power3[g-m]*W(cnt))++m;
 if(g<=10)m=g;
 U full=g==32?~U(0):(U(1)<<g)-1;
 auto table=[&](int i){return T(p,g,m,a+i*g,a+(i+1)*g);};
 if(g<=26){
   auto E=table(0),Y=table(2);
   for(int i=0;i<cnt;++i){
     auto t=tar+4*i;Hits h;
     E.scan(t[0],t[1],[&](U s,W c){h.emplace(s,c);});
     if(h.empty())continue;
     Y.scan(t[2],t[3],[&](U s,W c){
       auto r=h.equal_range(full^s);
       for(auto j=r.first;j!=r.second;++j)emit(i,j->second,c);
     });
   }
 }else{
   vector<Hits> e(cnt),y(cnt);
   {
     auto E=table(0);
     for(int i=0;i<cnt;++i)E.scan(tar[4*i],tar[4*i+1],[&](U s,W c){
       if(__builtin_popcount(s)<=g/2)e[i].emplace(s,c);
     });
   }
   {
     auto Y=table(2);
     for(int i=0;i<cnt;++i)Y.scan(tar[4*i+2],tar[4*i+3],[&](U s,W c){
       if(__builtin_popcount(s)<g-g/2){y[i].emplace(s,c);return;}
       auto r=e[i].equal_range(full^s);
       for(auto j=r.first;j!=r.second;++j)emit(i,j->second,c);
     });
   }
   vector<Hits>().swap(e);
   {
     auto E=table(0);
     for(int i=0;i<cnt;++i)E.scan(tar[4*i],tar[4*i+1],[&](U s,W c){
       if(__builtin_popcount(s)<=g/2)return;
       auto r=y[i].equal_range(full^s);
       for(auto j=r.first;j!=r.second;++j)emit(i,c,j->second);
     });
   }
 }
}
'''
    path = Path(tmp.name)
    (path/"s.cpp").write_text(src)
    libpath = path/"s.so"
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-fPIC", "-shared", str(path/"s.cpp"), "-o", str(libpath)], check=True)

cb = C.CFUNCTYPE(None, C.c_int, C.c_uint64, C.c_uint64)
ip = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
solve = C.CDLL(str(libpath)).solve
solve.argtypes = [C.c_int,C.c_int,C.c_int,ip,ip,cb]
solve.restype = None

def rows(p):
    d = n-p
    b = [1]
    for k in range(d):
        b.append(-b[-1]*(d-k)*pow(k+1,-1,p) % p)
    b = np.array(b,dtype=np.int64)
    x = (d-2*np.arange(d+1,dtype=np.int64)) % p
    x2 = x*x % p
    return np.array([b,b*x2%p,b*x%p,(b*x%p)*x2%p],dtype=np.int32)

quarter = {tuple(v[i]+(v[4-i]^t) for i in range(5))
           for v in itertools.product(range(2),repeat=5) for t in (0,1)}
fixed = {683*i for i in range(6)} | {4096,4097}

def admissible(h,y):
    if len(h)>2048:
        q = tuple(h[2048:2053])
        if not any(z[:len(q)]==q for z in quarter):
            return False
    if len(h)>=2053:
        if len({((h[2048+i]+y[2048+i]-1)//2)^((h[2052-i]-y[2052-i]+1)//2)
                for i in range(5)}) != 1:
            return False
    return all(b>=len(h) or (h[a]==h[b] and y[a]+y[b]==2)
               for a,b in ((2731,2734),(2732,2733)))

def extend(front,prev,p):
    start, end = n-prev+1, n-p+1
    r = rows(p)
    free = [k for k in range(start,end) if k not in fixed]
    known = [k for k in range(start,end) if k in fixed]
    a = np.ascontiguousarray(r[:,free])
    # At a prescribed zero H, E=H-1=-1 and Y=0.
    correction = r[:2,known].sum(axis=1,dtype=np.int32)
    targets = np.empty((len(front),4),dtype=np.int32)
    for i,(h,y) in enumerate(front):
        e = np.frombuffer(h,dtype=np.uint8).astype(np.int32)-1
        z = np.frombuffer(y,dtype=np.uint8).astype(np.int32)-1
        targets[i,:2] = (correction-r[:2,:start]@e)%p
        targets[i,2:] = (-r[2:,:start]@z)%p
    hits = []
    solve(p,len(free),len(front),a,targets,cb(lambda i,e,y:hits.append((i,e,y))))
    out = []
    for i,e,y in hits:
        dh = bytearray(end-start)
        dy = bytearray([1])*(end-start)
        for k in free:
            e,u = divmod(e,3)
            y,v = divmod(y,3)
            dh[k-start],dy[k-start] = (1,2,0)[u],(1,2,0)[v]
        assert e==y==0
        h = front[i][0]+dh
        z = front[i][1]+dy
        if admissible(h,z):
            out.append((h,z))
    return out

begin = time.monotonic()
peak = (len(front),last)
primes = list(reversed(list(map(int,primerange(4111,last)))))
print("Resumed unique zero prefix through depth 707; only stride 000000 remains.",flush=True)
for p in primes:
    gap = last-p
    elapsed = time.monotonic()-begin
    if elapsed>200 or (gap>=28 and elapsed>155):
        break
    if gap>=28:
        print("Starting gap",last,p,"parents",len(front),
              "sole zero",len(front)==1 and not any(front[0][0]),flush=True)
    t = time.monotonic()
    front = extend(front,last,p)
    assert front, "all-zero branch lost"
    if len(front)>peak[0]:
        peak = len(front),p
    if gap>=24 or len(front)>5 or p in (6163,5623,5569,4111):
        print("p/depth/count/seconds",p,n-p,len(front),round(time.monotonic()-t,2),flush=True)
    last = p
print("Exhausted through",last,"depth",n-last,"count",len(front),
      "stage peak",peak,"elapsed",round(time.monotonic()-begin,2),flush=True)
if len(front)<=20:
    for h,y in front:
        print("Nonzero H (k,H,Y):",[(k,h[k],y[k]-1) for k in range(len(h)) if h[k]])
else:
    raw = json.dumps([(h.hex(),y.hex(),1) for h,y in front]).encode()
    checkpoint = base64.b85encode(zlib.compress(raw,9)).decode()
    if len(checkpoint)<=6000:
        print("Checkpoint",checkpoint)
tmp.cleanup()
```
