```python
from pathlib import Path
import os, subprocess, sys, time

work = Path("/home/runner/work/_temp/w/tree28-k4ks6mc1")
assert (work / "H3.npy").is_file()
src = r"""
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t U;
typedef __uint128_t W;
#define P ((((U)1)<<61)-1)
static const int counts[15]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973};

static inline U red(W x) {
    U s=((U)x&P)+((U)(x>>61)&P)+(U)(x>>122);
    s=(s&P)+(s>>61);
    return s>=P?s-P:s;
}
static inline U dot(const U *a,const U *b,int n) {
    W t=0;
    for(int i=0;i<n;i++) t+=(W)a[i]*b[i];
    return red(t);
}
typedef struct {
    const U *H,*L;
    U *out,*ways[28];
    int m,s[28],off[15],bic;
} Ctx;

static void emit(Ctx *c,const U *w,int k,int lo,int hi) {
    const U *row=c->H+15*(c->off[k]+lo);
    #define CASE(K) case K: for(int i=lo;i<hi;i++,row+=15) *c->out++=dot(w,row,K+1); break;
    switch(k) {
        CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7)
        CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14)
    }
    #undef CASE
}
static void walk(Ctx *c,int d,int lo,U begin,U end,const U *f,int deg) {
    int t=c->s[d], k=c->s[c->m-1], pen=(d==c->m-2);
    U *ways=c->ways[d], base=ways[lo], moments[29];
    if(pen && !c->bic) {
        for(int j=0;j<=t+k;j++) moments[j]=dot(f,c->L+1+j,deg+1);
    }
    int v=lo;
    if(begin) {
        int upper=counts[t];
        while(v+1<upper) {
            int mid=(v+upper)/2;
            if(base-ways[mid]<=begin) v=mid; else upper=mid;
        }
    }
    for(;v<counts[t];v++) {
        U left=base-ways[v],right=base-ways[v+1];
        if(left>=end) break;
        U a=begin>left?begin-left:0, b=(end<right?end:right)-left;
        int nextlo=t==c->s[d+1]?v:0;
        const U *h=c->H+15*(c->off[t]+v);
        if(pen) {
            U w[15];
            if(c->bic) {
                w[0]=h[0];
                for(int j=1;j<=k;j++) {
                    U x=dot(h+1,c->L+1+j,t);
                    w[j]=x?P-x:0;
                }
            } else {
                for(int j=0;j<=k;j++) w[j]=dot(h,moments+j,t+1);
            }
            emit(c,w,k,nextlo+(int)a,nextlo+(int)b);
        } else {
            U prod[29];
            for(int j=0;j<=deg+t;j++) {
                W x=0;
                int low=j>t?j-t:0, high=j<deg?j:deg;
                for(int i=low;i<=high;i++) x+=(W)f[i]*h[j-i];
                prod[j]=red(x);
            }
            walk(c,d+1,nextlo,a,b,prod,deg+t);
        }
    }
}
U generate(const U *H,const U *L,int m,const int *s,U a,U b,U expected,U *out) {
    Ctx c={0};
    c.H=H; c.L=L; c.m=m; c.out=out;
    c.bic=(m==2 && s[0]==14 && s[1]==14);
    for(int t=1;t<=14;t++) c.off[t]=c.off[t-1]+counts[t-1];
    if(m<2 || m>27 || a>=b || b>expected) return 0;
    for(int d=m-1;d>=0;d--) {
        int t=s[d], n=counts[t]; c.s[d]=t;
        c.ways[d]=calloc((size_t)n+1,sizeof(U));
        if(!c.ways[d]) abort();
        for(int i=n-1;i>=0;i--)
            c.ways[d][i]=c.ways[d][i+1]+(d==m-1?1:c.ways[d+1][t==s[d+1]?i:0]);
    }
    if(c.ways[0][0]==expected) {
        U one=1;
        walk(&c,0,0,a,b,&one,0);
    }
    for(int d=0;d<m;d++) free(c.ways[d]);
    return (U)(c.out-out);
}
"""
(work/"eval28.c").write_text(src)
subprocess.run(["cc", "-O3", "-march=native", "-std=c11", "-shared", "-fPIC",
                str(work/"eval28.c"), "-o", str(work/"eval28.so")], check=True)

driver = r'''
import bisect, ctypes, hashlib, itertools, math, os, shutil, sys, time
from pathlib import Path
import numpy as np
W=Path(__file__).resolve().parent
P=2**61-1
C=[0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
OFF=[sum(C[:k]) for k in range(15)]
def parts(rem,low):
    if not rem:
        yield ()
    for k in range(low,min(rem,13)+1):
        for rest in parts(rem-k,k):
            yield (k,)+rest
profiles=list(parts(27,1))+[(14,14)]
def size(s):
    return math.prod(math.comb(C[k]+e-1,e) for k,g in itertools.groupby(s)
                     for e in [sum(1 for _ in g)])
starts=[0]
for s in profiles: starts.append(starts[-1]+size(s))
assert starts[-2:]==[1479817181,2023443032]
TOTAL=starts[-1]
B=4_000_000
NB=(TOTAL+B-1)//B
runs=W/"sorted"
runs.mkdir(exist_ok=True)
def path(b): return runs/f"{b:04d}.bin"
def length(b): return min(B,TOTAL-b*B)
lib=ctypes.CDLL(str(W/"eval28.so"))
gen=lib.generate
ptr=ctypes.c_void_p
u=ctypes.c_uint64
gen.argtypes=[ptr,ptr,ctypes.c_int,ptr,u,u,u,ptr]
gen.restype=u
tables={}
def get(q):
    if q not in tables:
        h=np.load(W/f"H{q}.npy",mmap_mode="r")
        l=np.array([0]+[pow(1-q**j,-1,P) for j in range(1,29)],dtype=np.uint64)
        assert h.shape==(sum(C),15) and h.dtype==np.dtype(np.uint64)
        tables[q]=(h,l)
    return tables[q]
S=[np.array(s,dtype=np.int32) for s in profiles]
def fill(start,stop,q=3):
    assert 0<=start<stop<=TOTAL
    h,l=get(q)
    out=np.empty(stop-start,dtype=np.uint64)
    d=bisect.bisect_right(starts,start)-1
    pos=start
    while pos<stop:
        end=min(starts[d+1],stop)
        written=gen(h.ctypes.data,l.ctypes.data,len(S[d]),S[d].ctypes.data,
                    pos-starts[d],end-starts[d],starts[d+1]-starts[d],
                    out.ctypes.data+8*(pos-start))
        assert written==end-pos,(d,pos,end,written)
        d+=1
        pos=end
    return out
def decode(rank):
    d=bisect.bisect_right(starts,rank)-1
    rank-=starts[d]
    s=profiles[d]
    ids=[]
    for j,k in enumerate(s):
        low=ids[-1]-OFF[k] if j and s[j-1]==k else 0
        e=s[j:].count(k)
        tail=size(s[j+e:])
        def ways(i): return math.comb(C[k]-i+e-1,e)*tail
        base=ways(low)
        hi=C[k]
        while low+1<hi:
            mid=(low+hi)//2
            if base-ways(mid)<=rank: low=mid
            else: hi=mid
        rank-=base-ways(low)
        ids.append(OFF[k]+low)
    assert rank==0
    return s,tuple(ids)
def reference(rank,q):
    s,ids=decode(rank)
    H,L=get(q)
    h=[[int(x) for x in H[i,:k+1]] for k,i in zip(s,ids)]
    l=[int(x) for x in L]
    if s==(14,14):
        a,b=h
        return (a[0]*b[0]-sum(a[i]*b[j]*l[i+j] for i in range(1,15)
                              for j in range(1,15)))%P
    f=[1]
    for g in h:
        tmp=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g): tmp[i+j]+=x*y
        f=[x%P for x in tmp]
    return sum(x*l[j] for j,x in enumerate(f,1))%P
def progress():
    done=[b for b in range(NB) if path(b).is_file()]
    assert all(path(b).stat().st_size==8*length(b) for b in done)
    return done
def build(seconds):
    tic=time.monotonic()
    done=set(progress())
    missing=[b for b in range(NB) if b not in done]
    if missing:
        required=8*sum(length(b) for b in missing)
        assert shutil.disk_usage(W).free>required+2_000_000_000
    added=0
    for b in missing:
        if time.monotonic()-tic>=seconds: break
        v=fill(b*B,b*B+length(b))
        v.sort()
        tmp=path(b).with_suffix(".part")
        v.tofile(tmp)
        os.replace(tmp,path(b))
        added+=len(v)
        done.add(b)
    print("sorted runs",len(done),"/",NB,"trees persisted",sum(length(b) for b in done),
          "added",added,"seconds",round(time.monotonic()-tic,2),flush=True)
'''
(work/"search28.py").write_text(driver)
sys.path.insert(0,str(work))
import search28 as z
import hashlib, random
import numpy as np

idx=z.profiles.index((1,13,13))
x=z.fill(z.starts[idx],z.starts[idx]+z.C[13])
y=z.fill(z.starts[-2],z.starts[-2]+z.C[14])
digest=hashlib.sha256(np.sort(np.concatenate([x,y])).astype("<u8").tobytes()).hexdigest()
assert digest=="96dccb9becd9dd6af754853402ec77cdd324320681e8842742b9584aa0292373"
assert int(z.fill(0,1)[0])==3216789957609480
rng=random.Random(28)
for q in (2,3):
    for rank in [0,z.TOTAL-1,z.starts[-2]-1,z.starts[-2]]+[rng.randrange(z.TOTAL) for _ in range(32)]:
        assert int(z.fill(rank,rank+1,q)[0])==z.reference(rank,q)
print("validated pooled slice digest",digest,"profiles including bicentroid",len(z.profiles),flush=True)
z.build(175)
```
