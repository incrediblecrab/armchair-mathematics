```python
from pathlib import Path
import tempfile, subprocess, sys

root = Path(tempfile.mkdtemp(prefix="prime_shell_", dir=".")).resolve()
print("checkpoint directory:", root, flush=True)

src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
#include <limits>
using U = uint64_t;
using I = uint32_t;
constexpr U lanes=0x0001000100010001ULL;
static inline U add(U x,U y,unsigned p) {
    U z=x+y;
    return z-p*(((z+(32768-p)*lanes)>>15)&lanes);
}
static inline U mix(U x) {
    x ^= x>>29; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x>>32; x *= 0x9e3779b97f4a7c15ULL;
    return x;
}
static std::vector<U> sums(const U* c,int g,unsigned p) {
    std::vector<U> v(size_t(1)<<g);
    for(int i=0;i<g;i++) for(size_t j=0;j<(size_t(1)<<i);j++)
        v[j+(size_t(1)<<i)]=add(v[j],c[i],p);
    return v;
}
struct Tab {
    std::vector<U> key;
    std::vector<I> val;
    size_t mask;
    Tab(size_t bound) {
        size_t z=2;
        while(z<2*bound) z*=2;
        key.resize(z); val.resize(z); mask=z-1;
    }
    void clear(){std::fill(key.begin(),key.end(),~U(0));}
    void insert(U k,I v){
        size_t j=mix(k)&mask;
        while(key[j]!=~U(0)) j=(j+1)&mask;
        key[j]=k; val[j]=v;
    }
    template<class F> void find(U k,F&& f) const {
        size_t j=mix(k)&mask;
        for(;key[j]!=~U(0);j=(j+1)&mask) if(key[j]==k) f(val[j]);
    }
};
struct Entry { U v; I mask; };
struct Parts {
    int a; unsigned p;
    std::vector<Entry> A,B;
    std::vector<I> start;
    size_t bound;
    Parts(const U* cols,int g,unsigned mod):a(g/2),p(mod),start(mod+1) {
        auto av=sums(cols,a,p), bv=sums(cols+a,g-a,p);
        for(I i=0;i<av.size();i++) A.push_back({av[i],i});
        std::sort(A.begin(),A.end(),[](auto& x,auto& y){
            return (x.v&65535)<(y.v&65535);
        });
        for(U b:bv) start[(b&65535)+1]++;
        size_t mx=*std::max_element(start.begin(),start.end());
        for(unsigned j=0;j<p;j++) start[j+1]+=start[j];
        auto pos=start;
        B.resize(bv.size());
        for(I i=0;i<bv.size();i++) B[pos[bv[i]&65535]++]={bv[i],I(i<<a)};
        bound=mx*A.size();
    }
    template<class F> inline void bucket(int t,F&& emit) const {
        for(auto x:A) {
            int b=t-int(x.v&65535); if(b<0) b+=p;
            for(I j=start[b];j<start[b+1];j++)
                emit(add(x.v,B[j].v,p),x.mask|B[j].mask);
        }
    }
};
extern "C" int run(int g,unsigned p,const U* lc,const U* rc,const U* ds,
                    int nd,int lo,int hi,I* out,int cap) {
    int count=0;
    auto hit=[&](I j,I a,I b){
        if(count<cap) {
            out[3*count]=j; out[3*count+1]=a; out[3*count+2]=b; ++count;
        } else count=cap+1;
    };
    if(g<=20) {
        auto l=sums(lc,g,p),r=sums(rc,g,p);
        Tab tab(l.size()); tab.clear();
        for(I i=0;i<l.size();i++) tab.insert(l[i],i);
        for(int j=0;j<nd;j++) for(I b=0;b<r.size();b++){
            if(count>cap) return -1;
            tab.find(add(r[b],ds[j],p),[&](I a){hit(j,a,b);});
        }
    } else {
        Parts l(lc,g,p),r(rc,g,p);
        if(l.bound>(1u<<23)) return -2;
        Tab tab(l.bound);
        for(int t=lo;t<hi;t++){
            tab.clear();
            l.bucket(t,[&](U k,I a){tab.insert(k,a);});
            for(int j=0;j<nd;j++) {
                int target=t-int(ds[j]&65535); if(target<0) target+=p;
                r.bucket(target,[&](U k,I b){
                    tab.find(add(k,ds[j],p),[&](I a){hit(j,a,b);});
                });
                if(count>cap) return -1;
            }
        }
    }
    return count;
}
"""
subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-shared","-fPIC",
                "-o",str(root/"join.so")],input=src,text=True,check=True)

driver = r'''
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import ctypes as C, json, sys
import numpy as np
from sympy import primerange

root=Path(__file__).resolve().parent
n=int(sys.argv[1])
deadline=monotonic()+float(sys.argv[2])
m=n-3
prime=set(map(int,primerange(2,n+2)))
H={}
for p in prime:
    h=p
    while h<=m:
        if 2*h>n: H[h]=p
        h*=p
hs=sorted(H,reverse=True)
lane=0x0001000100010001
def add(x,y,p):
    z=x+y
    return z-p*(((z+(32768-p)*lane)>>15)&lane)
def neg(x,p):
    return sum(((-(x>>(16*s)&65535))%p)<<(16*s) for s in range(4))
@lru_cache(maxsize=5)
def cols(h):
    p=H[h]; r=m-h
    v=1; row=[]
    for i in range(r+1):
        row.append((v if i%2==0 else -v)%p)
        v=v*(r-i)//(i+1)
    return [sum(row[j-s]<<(16*s) for s in range(4) if 0<=j-s<=r)
            for j in range(r+4)]
def sig(mask,c,off,p):
    z=0
    while mask:
        u=mask&-mask
        z=add(z,c[off+u.bit_length()-1],p)
        mask^=u
    return z

lib=C.CDLL(str(root/'join.so'))
u64=np.ctypeslib.ndpointer(np.uint64,ndim=1,flags="C_CONTIGUOUS")
u32=np.ctypeslib.ndpointer(np.uint32,ndim=2,flags="C_CONTIGUOUS")
lib.run.argtypes=[C.c_int,C.c_uint,u64,u64,u64,C.c_int,C.c_int,C.c_int,u32,C.c_int]
lib.run.restype=C.c_int
state=root/f'state{n}.json'
def save(i,w,par,bucket=0,pending=()):
    tmp=state.with_suffix('.tmp')
    tmp.write_text(json.dumps([i,w,par,bucket,pending],separators=(',',':')))
    tmp.replace(state)
if state.exists():
    i,w,parents,begin,pending=json.loads(state.read_text())
else:
    i,w,parents,begin,pending=0,1,[(0,0),(0,1)],0,[]
cap=180000
buf=np.empty((cap,3),dtype=np.uint32)

while n+1-2*w>24 and i<len(hs):
    j=i
    # Fuse a weak prime-power shell with its prime successor if it would
    # introduce many bits. Check the weak congruences on every prime match.
    if (H[hs[i]]!=hs[i] and n+1-hs[i]-w>=5 and i+1<len(hs)
        and hs[i+1]==H[hs[i+1]] and n+1-hs[i+1]-w<=32):
        j+=1
    h=hs[j]; p=H[h]; W=n+1-h; g=W-w
    if g>32 or (g>20 and p<1000):
        print('BLOCKED',h,'gap',g,'p',p,flush=True); break
    c=cols(h)
    gr=defaultdict(list); lv={}; rv={}
    for L,R in parents:
        if L not in lv: lv[L]=sig(L,c,0,p)
        if R not in rv: rv[R]=sig(R,c,g,p)
        gr[add(rv[R],neg(lv[L],p),p)].append((L,R))
    keys=list(gr); groups=[gr[k] for k in keys]
    args=[np.asarray(z,dtype=np.uint64) for z in (c[w:],c[:g],keys)]
    if (1<<g)*len(keys)>1<<35:
        print('BLOCKED',h,'groups',len(keys),'gap',g,flush=True); break
    limit=1 if g<=20 else p
    step=limit if g<=20 else max(4,min(1024,(15_000_000*p)//((1<<g)*(1+len(keys)))))
    weak=[(q,cols(q),H[q],W-(n+1-q)) for q in hs[i:j]]
    t=begin
    while t<limit:
        if monotonic()>deadline:
            save(i,w,parents,t,pending)
            print('PAUSE last completed',hs[i-1] if i else None,'width',w,
                  'parents',len(parents),'center',n+1-2*w,'next',h,
                  'completed buckets',t,'of',limit,'partial matches',len(pending),flush=True)
            sys.exit()
        stop=min(t+step,limit)
        count=lib.run(g,p,*args,len(keys),t,stop,buf,cap)
        if count<0:
            print('BLOCKED in join',h,'code',count,'last completed',hs[i-1],flush=True)
            sys.exit()
        for grp,a,b in buf[:count].tolist():
            for L,R in groups[grp]:
                l=L|(a<<w); rr=(R<<g)|b
                if all(sig(l&((1<<(W-d))-1),cc,0,pp)==sig(rr>>d,cc,0,pp)
                       for _,cc,pp,d in weak):
                    pending.append((l,rr))
                    if len(pending)>cap:
                        print('BLOCKED output budget',h,'last completed',hs[i-1],flush=True)
                        sys.exit()
        t=stop
    w,parents,i,begin,pending=W,pending,j+1,0,[]
    assert (0,0) in map(tuple,parents)
    save(i,w,parents)
    print('DONE',hs[i-1], 'width',w,'parents',len(parents),'center',n+1-2*w,
          'fused' if weak else '',flush=True)

if n+1-2*w<=24:
    z=n+1-2*w
    coeff=[]; v=1
    for k in range(m+1):
        coeff.append(v if k%2==0 else -v); v=v*(m-k)//(k+1)
    zero=(0,)*4
    def column(k):
        return tuple(coeff[k-s] if 0<=k-s<=m else 0 for s in range(4))
    def plus(a,b): return tuple(x+y for x,y in zip(a,b))
    def rows(start,width):
        a=[zero]
        for k in range(start,start+width):
            c=column(k); a += [plus(x,c) for x in a]
        return a
    half=z//2
    table=defaultdict(list)
    for a,v in enumerate(rows(w,half)): table[v].append(a)
    right=rows(w+half,z-half)
    hits=0
    for L,R in parents:
        mask=L|(R<<(n+1-w)); x=mask; v=zero
        while x:
            u=x&-x; v=plus(v,column(u.bit_length()-1)); x^=u
        for b,y in enumerate(right):
            target=tuple(-t-s for t,s in zip(v,y))
            for a in table.get(target,()):
                F=mask|(a<<w)|(b<<(w+half))
                if not F: continue
                support=[k for k in range(n+1) if F>>k&1]
                hi=[]
                for d in range(n,-1,-1):
                    nd=sum((-1)**(d-k)*comb(d,k) for k in support if k<=d)
                    hi.append(nd)
                    if nd: break
                assert len(hi)>=5
                print('CERTIFICATE',n,support,'Newton coefficients from n down to',d,hi,flush=True)
                hits+=1
    print('EXACT CENTER COMPLETE',n,'nonconstant hits with F(0)=0:',hits,flush=True)
'''
(root/"driver.py").write_text(driver)
subprocess.run([sys.executable,"-u",str(root/"driver.py"),"8194","255"],check=True)
```
