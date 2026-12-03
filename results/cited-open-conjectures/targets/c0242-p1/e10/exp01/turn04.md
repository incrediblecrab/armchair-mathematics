```python
from math import comb
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import numpy as np
from sympy import primerange

# The last completely enumerated frontier in output 3 was the single
# all-zero prefix through d=3338, including both ends.
n = 8199
mid = n // 2
start = 3338
front = [(0, 0)]

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
struct E{int x,y,u,v; U s,pos;};
struct Link{int u,v,next; U s,pos;};
inline int rd(int a,int p){return a<0?a+p:(a>=p?a-p:a);}
struct Side{
 int p,q,g,s,h;
 vector<E>A,B,C,D;
 vector<vector<int>> bb,dd;
 vector<int> head,nxt;
 vector<V> ok;
 vector<E> block(const int*w,int k,int len){
   vector<E>a(1,E{0,0,0,0,0,0});
   for(;len--;k++){
     int z=a.size(); a.resize(3*z); const int*c=w+4*k; U bit=U(1)<<k;
     for(int i=0;i<z;i++){
       E e=a[i];
       a[z+i]={rd(e.x+c[0],p),rd(e.y+c[1],p),rd(e.u+c[2],q),rd(e.v+c[3],q),e.s|bit,e.pos|bit};
       a[2*z+i]={rd(e.x-c[0],p),rd(e.y-c[1],p),rd(e.u-c[2],q),rd(e.v-c[3],q),e.s|bit,e.pos};
     }
   }
   return a;
 }
 void tails(const int*w,int l,int u,int v){
   if(!l){unsigned k=u*q+v;ok[k>>6]|=V(1)<<(k&63);return;}
   tails(w+4,l-1,u,v);
   tails(w+4,l-1,rd(u+w[2],q),rd(v+w[3],q));
   tails(w+4,l-1,rd(u-w[2],q),rd(v-w[3],q));
 }
 bool accept(int u,int v)const{
   unsigned k=u*q+v;return (ok[k>>6]>>(k&63))&1;
 }
 unsigned hash(int x,int y)const{
   U z=x*p+y;z^=z>>16;z*=0x7feb352dU;z^=z>>15;return z&(head.size()-1);
 }
 Side(int pp,int qq,int gg,int ss,const int*w):p(pp),q(qq),g(gg),s(ss),h(g/2){
   ok.resize((q*q+63)/64);tails(w+4*g,s,0,0);
   if(g<=22){
     A=block(w,0,h);C=block(w,h,g-h);
     unsigned sz=1;while(sz<2*A.size())sz*=2;head.assign(sz,-1);nxt.resize(A.size());
     for(int i=0;i<(int)A.size();i++){unsigned b=hash(A[i].x,A[i].y);nxt[i]=head[b];head[b]=i;}
   }else{
     int a=h/2,c=(g-h)/2;
     A=block(w,0,a);B=block(w,a,h-a);C=block(w,h,c);D=block(w,h+c,g-h-c);
     bb.resize(p);dd.resize(p);
     for(int j=0;j<(int)B.size();j++)bb[B[j].x].push_back(j);
     for(int j=0;j<(int)D.size();j++)dd[D[j].x].push_back(j);
   }
 }
 template<class Emit> bool walk(const int*t,Emit emit)const{
   int x=t[0],y=t[1],u=t[2],v=t[3];
   if(g<=22){
     for(const E &c:C){
       int xx=rd(x-c.x,p),yy=rd(y-c.y,p);
       for(int i=head[hash(xx,yy)];i!=-1;i=nxt[i]){
         const E &a=A[i];
         if(a.x==xx && a.y==yy && accept(rd(rd(u-c.u,q)-a.u,q),rd(rd(v-c.v,q)-a.v,q)))
           if(!emit(a.s|c.s,a.pos|c.pos))return false;
       }
     }
   }else{
     vector<int>hd(p);vector<Link>links;
     for(int z=0;z<p;z++){
       fill(hd.begin(),hd.end(),-1);links.clear();
       for(const E &a:A)for(int j:bb[rd(z-a.x,p)]){
         const E &b=B[j];int yy=rd(a.y+b.y,p),id=links.size();
         links.push_back({rd(a.u+b.u,q),rd(a.v+b.v,q),hd[yy],a.s|b.s,a.pos|b.pos});
         hd[yy]=id;
       }
       int want=rd(x-z,p);
       for(const E &c:C)for(int j:dd[rd(want-c.x,p)]){
         const E &d=D[j];
         int yy=rd(y-rd(c.y+d.y,p),p),uu=rd(u-rd(c.u+d.u,q),q),vv=rd(v-rd(c.v+d.v,q),q);
         for(int i=hd[yy];i!=-1;i=links[i].next){
           const Link &a=links[i];
           if(accept(rd(uu-a.u,q),rd(vv-a.v,q)))
             if(!emit(a.s|c.s|d.s,a.pos|c.pos|d.pos))return false;
         }
       }
     }
   }
   return true;
 }
};
extern "C" void* init(int p,int q,int g,int s,const int*w){return new Side(p,q,g,s,w);}
extern "C" void drop(void*z){delete (Side*)z;}
extern "C" int join(void*yp,void*xp,const int*yt,const int*xt,V*out,int cap,V*stat){
 Side &Y=*(Side*)yp,&X=*(Side*)xp;
 vector<V> ys;int cnt=0;stat[0]=stat[1]=0;
 if(!Y.walk(yt,[&](U s,U pos){
   if(++stat[0]>5000000)return false;ys.push_back((V(s)<<32)|pos);return true;
 }))return -1;
 sort(ys.begin(),ys.end());
 U all=Y.g==32?~U(0):((U(1)<<Y.g)-1);
 if(!X.walk(xt,[&](U sx,U px){
   ++stat[1];U sy=all^sx;V key=V(sy)<<32;
   for(auto it=lower_bound(ys.begin(),ys.end(),key);it!=ys.end()&&U(*it>>32)==sy;++it){
     if(cnt==cap)return false;U py=U(*it);
     out[cnt++]=(V(px|py)<<32)|(px|(sy^py));
   }
   return true;
 }))return -2;
 return cnt;
}
'''

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def setup():
    rules = []
    for m,p in [(12,683),(7,1171),(2,4099),(9,911)]:
        vals = [0]
        for j in range(m+1):
            c = (-1)**j*comb(m,j)
            vals += [v+c for v in vals]
        good = [i for i,v in enumerate(vals) if v%p==0]
        print("stride",p,"allowed",len(good),"shifts",n-m*p+1)
        for h in range(n-m*p+1):
            loc = [h+j*p for j in range(m+1)]
            def fold(mask):
                l=r=0
                for j in bits(mask):
                    k=loc[j]
                    if k<=mid:l |= 1<<k
                    else:r |= 1<<(n-k)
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

def tests_at(d):
    assigned=(1<<(d+1))-1
    tests=[]
    for a,b,opts in rules:
        a&=assigned;b&=assigned
        allowed={(l&a,r&b) for l,r in opts}
        if len(allowed)<1<<(a.bit_count()+b.bit_count()):tests.append((a,b,allowed))
    return tests

class Truncated(Exception):pass

def stage(p,d,q,e,prev,front):
    free=[k for k in range(prev+1,d+1) if not ((zl&zr)>>k)&1]
    tail=[k for k in range(d+1,e+1) if not ((zl&zr)>>k)&1]
    g=len(free)
    if g<20 or len(tail)>14:q,tail=1,[]
    if g>32:raise Truncated(("gap",g))
    mods=p,p,q,q
    wp=[rows(k,p) for k in free]+[(0,)*4]*len(tail)
    wq=[rows(k,q) for k in free+tail]
    base=[sum(z[i] for z in w) for w in (wp,wq) for i in (1,3)]
    def mk(i):
        w=np.array([[a[i],a[i+2],b[i],b[i+2]] for a,b in zip(wp,wq)],dtype=np.int32)
        return lib.init(p,q,g,len(tail),w.ctypes.data)
    obj=[mk(0),mk(1)]
    @lru_cache(maxsize=20000)
    def old(k):return rows(k,p)+rows(k,q)
    @lru_cache(maxsize=20000)
    def sums(x):
        a=[0]*8
        for k in bits(x):
            z=old(k)
            for i in range(8):a[i]+=z[i]
        return a
    @lru_cache(maxsize=20000)
    def lift(x):return sum(1<<free[i] for i in bits(x))
    tests=tests_at(d)
    nxt=[]
    out=np.empty(150000,dtype=np.uint64)
    stat=np.empty(2,dtype=np.uint64)
    try:
        for L,R in front:
            if monotonic()>deadline:raise Truncated("time")
            l,r=sums(L),sums(R)
            yt=np.array([(r[j]-l[j])%m for j,m in zip((0,2,4,6),mods)],dtype=np.int32)
            xt=np.array([(-r[j]-l[j]-v)%m for j,m,v in zip((1,3,5,7),mods,base)],dtype=np.int32)
            cnt=lib.join(*obj,yt.ctypes.data,xt.ctypes.data,out.ctypes.data,len(out),stat.ctypes.data)
            if cnt<0:raise Truncated(("Y cap" if cnt==-1 else "pair cap",stat.tolist()))
            if g>=26 and len(front)==1:
                print("wide",p,"lookahead",q,"extendible Y,X",stat.tolist(),
                      "complementary joins",cnt,flush=True)
            for item in out[:cnt]:
                v=int(item);nl=L|lift(v>>32);nr=R|lift(v&0xffffffff)
                if nl&zl or nr&zr:continue
                if all((nl&a,nr&b) in good for a,b,good in tests):
                    nxt.append((nl,nr))
                    if len(nxt)>60000:raise Truncated("frontier cap")
        assert (0,0) in nxt
        return nxt
    finally:
        for z in obj:lib.drop(z)
        old.cache_clear();sums.cache_clear();lift.cache_clear()

def finish(prev,front):
    N=n-3
    row=[1]
    for j in range(N):row.append(-row[-1]*(N-j)//(j+1))
    def col(k):return tuple(row[k-h] if h<=k<=h+N else 0 for h in range(4))
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    zero=(0,0,0,0)
    tests=tests_at(mid)
    a=b=0
    for lm,rm,_ in tests:a|=lm;b|=rm
    def groups(forced,side,touched):
        options=[(0,zero)]
        for k in range(prev+1,mid+1):
            if (forced>>k)&1:continue
            z=col(n-k if side else k)
            options += [(mask|(1<<k),add(v,z)) for mask,v in options]
        out=defaultdict(list)
        for mask,v in options:out[mask&touched].append((mask,v))
        return out
    left,right=groups(zl,0,a),groups(zr,1,b)
    hist=Counter()
    for L,R in front:
        off=zero
        for k in bits(L):off=add(off,col(k))
        for k in bits(R):off=add(off,col(n-k))
        for lkey,ls in left.items():
            for rkey,rs in right.items():
                if not all(((L|lkey)&lm,(R|rkey)&rm) in allowed for lm,rm,allowed in tests):
                    continue
                for lm,v in ls:
                    a0,a1,a2,a3=add(off,v)
                    for rm,(b0,b1,b2,b3) in rs:
                        S=a0+b0,a1+b1,a2+b2,a3+b3
                        mask=sum(1<<i for i,s in enumerate(S) if s==0)
                        hist[mask]+=1
                        if mask==15:
                            support=sorted([*bits(L|lm),*(n-k for k in bits(R|rm))])
                            print("EXACT ZERO: support",support,"differences",S,flush=True)
    print("EXHAUSTED; exact window zero-mask counts (bit h = window h is zero)",
          sorted(hist.items()),"total",sum(hist.values()),"nonconstant hits",hist[15]-1)

with TemporaryDirectory(prefix="degree8199-") as tmp:
    path=Path(tmp)
    (path/"s.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fPIC","-shared",
                    str(path/"s.cpp"),"-o",str(path/"s.so")],check=True)
    lib=ct.CDLL(str(path/"s.so"))
    I=ct.c_int;P=ct.c_void_p
    lib.init.argtypes=[I,I,I,I,P];lib.init.restype=P
    lib.join.argtypes=[P,P,P,P,P,I,P];lib.join.restype=I
    lib.drop.argtypes=[P];lib.drop.restype=None
    rules,zl,zr=setup()
    # Check bit encoding, residue targets, and all join multiplicities.
    from itertools import product
    rng=np.random.default_rng(8199)
    g=5;p=5
    w=rng.integers(p,size=(2,g,4),dtype=np.int32);w[:,:,2:]=0
    objs=[lib.init(p,1,g,0,z.ctypes.data) for z in w]
    yt=np.array([1,0,0,0],dtype=np.int32);xt=np.array([0,2,0,0],dtype=np.int32)
    out=np.empty(1024,dtype=np.uint64);stat=np.empty(2,dtype=np.uint64)
    got=lib.join(*objs,yt.ctypes.data,xt.ctypes.data,out.ctypes.data,len(out),stat.ctypes.data)
    want=[]
    for digs in product(range(4),repeat=g):
        l=np.array([z>>1 for z in digs]);r=np.array([z&1 for z in digs])
        if np.array_equal(((l-r)@w[0])%p,yt) and np.array_equal(((l+r-1)@w[1])%p,xt):
            L=sum(int(v)<<i for i,v in enumerate(l));R=sum(int(v)<<i for i,v in enumerate(r))
            want.append((L<<32)|R)
    assert got==len(want) and sorted(map(int,out[:got]))==sorted(want)
    for z in objs:lib.drop(z)
    primes=list(reversed(list(map(int,primerange(mid+1,n+1)))))
    prev=start;peak=64;anchor=start;deadline=monotonic()+240
    print("resume",n-prev,"d",prev,"unique prefix zero",flush=True)
    for ix,p in enumerate(primes):
        d=n-p
        if d<=prev:continue
        q=primes[ix+1] if ix+1<len(primes) else 1
        e=n-q if q!=1 else d
        try:nxt=stage(p,d,q,e,prev,front)
        except Truncated as err:
            print("TRUNCATED before",p,"reason",err,"last complete d",prev,
                  "count",len(front),"last zero-only d",anchor,"peak",peak,flush=True)
            if len(front)<=8:print("boundary supports",[(list(bits(l)),list(bits(r))) for l,r in front])
            break
        if d-prev>=24 or len(nxt)>1 or ix%30==0 or ix==len(primes)-1:
            print("stage",p,"d",d,"joined",len(nxt),flush=True)
        prev,front=d,nxt
        if front==[(0,0)]:anchor=d
        peak=max(peak,len(front))
    else:
        print("all",len(primes),"outer primes exhausted; peak",peak,"center frontier",
              len(front),"last zero-only d",anchor,flush=True)
        if len(front)<=8:print("boundary supports",[(list(bits(l)),list(bits(r))) for l,r in front])
        finish(prev,front)
```
