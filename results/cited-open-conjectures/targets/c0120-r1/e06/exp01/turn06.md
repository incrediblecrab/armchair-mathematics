```python
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd
from collections import defaultdict
from time import monotonic
from tempfile import TemporaryDirectory
import subprocess, ctypes as C, shutil
import numpy as np

W=160
Z=1<<W
clock=monotonic()
def guard():
    if monotonic()-clock>265: raise TimeoutError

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
@lru_cache(8192)
def digs(p):
    a=[]
    while p:
        a.append(p&(Z-1))
        p>>=W
    return tuple(a)
@cache
def geom(n):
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
        A=tuple(p(0,i) for i in range(1,n-1))
        B=tuple(p(i,n-1) for i in range(1,n-1))
        rows.append((T,A,B))
        arc.cache_clear()
    return rows
@lru_cache(16384)
def norm(row):
    shift=min(((p&-p).bit_length()-1)//W for p in row if p)
    g=gcd(*(gcd(*digs(v)) for v in row))
    return tuple((p>>(W*shift))//g for p in row)
def records(n,r,s,H):
    lo,hi=max(0,H-s),min(r,H)
    uniq={}
    for T,A,B in geom(n):
        for i,j in combinations(range(n-2),2):
            guard()
            def product(fs):
                out={0:1}
                for f in sorted(fs,key=len): out=mul(out,f)
                return out
            base=product([B[i]]*(r-hi)+[B[j]]*(s-H+lo))
            polys=[mul(base,product([A[i]]*h+[A[j]]*(H-h)+[B[i]]*(hi-h)+[B[j]]*(h-lo)))
                   for h in range(lo,hi+1)]
            for k in set().union(*polys):
                raw=tuple(f.get(k,0) for f in polys)
                key=norm(raw)
                if key in uniq: uniq[key][0]+=1
                else: uniq[key]=[1,(T,i+1,j+1,k,raw)]
    return uniq

# Exact native checker. Python bounds the sum of every convolution before entry;
# unsigned 128 bits therefore suffices for every 2x2 determinant comparison.
native=r'''
#include <stdint.h>
#include <vector>
#include <algorithm>
using U=uint64_t;
using Wide=__uint128_t;
struct Term {int j; U v;};
struct Row {std::vector<Term> p[3];};
extern "C" int check(const U* A,const U* B,const U* ac,const U* bc,
                     int na,int nb,int m,int da,int db,U* result) {
    auto prep=[&](const U* p,int n,int d){
        std::vector<Row> v(n);
        for(int i=0;i<n;++i) for(int h=0;h<m;++h) for(int j=0;j<d;++j)
            if(U x=p[(i*m+h)*d+j]) v[i].p[h].push_back({j,x});
        return v;
    };
    auto L=prep(A,na,da),R=prep(B,nb,db);
    const int d=da+db-1;
    if(d>70) return 3;
    U slices=0,mixed=0,pairs=0,triples=0,gap=0;
    for(int i=0;i<na;++i) for(int k=0;k<nb;++k){
        U total[70]={}; int active=0, latest=-1,earliest=d,first=d,last=-1;
        for(int h=0;h<m;++h){
            auto &a=L[i].p[h],&b=R[k].p[h];
            if(a.empty()||b.empty()) continue;
            ++active;
            U one[70]={};
            for(auto x:a) for(auto y:b) one[x.j+y.j]+=x.v*y.v;
            int lo=a.front().j+b.front().j, hi=a.back().j+b.back().j;
            first=std::min(first,lo); last=std::max(last,hi);
            int ml=lo,mr=lo;
            for(int j=lo;j<=hi;++j){
                total[j]+=one[j];
                if(one[j]>one[ml]) ml=mr=j;
                else if(one[j]==one[ml]) mr=j;
            }
            latest=std::max(latest,ml); earliest=std::min(earliest,mr);
        }
        if(!active) continue;
        U mult=ac[i]*bc[k];
        ++pairs; slices+=mult; if(active>1) mixed+=mult;
        if(active>1 && latest-earliest>(int)gap){
            gap=latest-earliest; result[5]=i; result[6]=k;
        }
        for(int j=first+1;j<last;++j){
            ++triples;
            if(!total[j] || Wide(total[j])*total[j]<Wide(total[j-1])*total[j+1]){
                result[5]=i;result[6]=k;result[7]=j; return total[j]?1:2;
            }
        }
    }
    result[0]=slices;result[1]=mixed;result[2]=pairs;result[3]=triples;result[4]=gap;
    return 0;
}
'''
tmp=TemporaryDirectory()
so=tmp.name+"/exact.so"
subprocess.run([shutil.which("c++") or "g++","-x","c++","-","-O3","-shared","-fPIC","-o",so],
               input=native.encode(),check=True)
lib=C.CDLL(so)
ptr=C.POINTER(C.c_uint64)
lib.check.argtypes=[ptr]*4+[C.c_int]*5+[ptr]
def pp(a): return a.ctypes.data_as(ptr)
def pack(rows,weights,rev):
    m=len(weights)
    d=max(len(digs(p)) for row in rows for p in row)
    arr=np.zeros((len(rows),m,d),dtype=np.uint64)
    counts=np.zeros(len(rows),dtype=np.uint64)
    bound=0
    for i,(row,(count,_)) in enumerate(rows.items()):
        counts[i]=count
        s=0
        for h,p in enumerate(reversed(row) if rev else row):
            c=[weights[h]*x for x in digs(p)]
            s+=sum(c)
            arr[i,h,:len(c)]=c
        bound=max(bound,s)
    return arr,counts,bound
def unpack(k,d):
    a=[]
    for _ in range(d):
        x=(k+128)%256-128
        a.append(x)
        k=(k-x)//256
    assert k==0
    return tuple(a)
def witness(rows,i):
    T,a,b,k,raw=list(rows.values())[int(i)][1]
    return (T,a,b,unpack(k,len(T))),raw

def run(n,r,s,H):
    guard()
    L=records(6,r,s,H)
    R=L if n==6 and r==s else records(n,s,r,H)
    weights=[comb(r,h)*comb(s,H-h) for h in range(max(0,H-s),min(r,H)+1)]
    a,ac,ab=pack(L,weights,False)
    b,bc,bb=pack(R,[1]*len(weights),True)
    result=np.zeros(8,dtype=np.uint64)
    assert sum(map(int,ac))*sum(map(int,bc))<1<<64
    bound=ab*bb
    if bound>=1<<64:
        # Split only as needed and constrain each Cartesian block by the maximum
        # row sum. Do not silently skip a block that needs arbitrary precision.
        print("need larger bound",n,r,s,H,bound,flush=True)
        return None
    status=lib.check(pp(a),pp(b),pp(ac),pp(bc),len(a),len(b),len(weights),a.shape[2],b.shape[2],pp(result))
    ix,iy=map(int,result[5:7])
    witness_data=None
    if status or result[4]>=2:
        le,l=witness(L,ix)
        re,rr=witness(R,iy)
        pieces=tuple(w*x*y for w,x,y in zip(weights,l,reversed(rr)))
        witness_data=(le,re,tuple(digs(v) for v in pieces),digs(sum(pieces)))
    if status:
        print("CANDIDATE",n+1,r,s,H,status,witness_data,flush=True)
        raise SystemExit
    return list(map(int,result[:5])),witness_data

tot={}
def keep(n,r,s,H,ans,sym=False):
    if ans is None: return
    (sl,mi,pa,tr,g),ex=ans
    row=tot.setdefault((n,H),[0,0,0,0,0,-1,None])
    mult=2 if sym and r!=s else 1
    for i,x in enumerate((1,sl,mi,pa,tr)): row[i]+=mult*x
    if g>row[5]: row[5:]=g,(r,s,ex)

try:
    for s in range(1,9):
        for r in range(1,s+1):
            for H in (1,2):
                keep(6,r,s,H,run(6,r,s,H),True)
        print("A7 through max power",s,"H=1,2 stats",
              [tot[6,H][:6] for H in (1,2)],"elapsed",round(monotonic()-clock,1),flush=True)
    for H in (1,2):
        print("A7 maximum mode gap witness H",H,tot[6,H][6],flush=True)
    for mx in range(1,9):
        for r,s in [(r,s) for r in range(1,mx+1) for s in range(1,mx+1) if max(r,s)==mx]:
            for H in (1,2):
                keep(8,r,s,H,run(8,r,s,H))
            print("A9 finished r,s",r,s,"H=1,2 cumulative",
                  [tot[8,H][:6] for H in (1,2)],"elapsed",round(monotonic()-clock,1),flush=True)
except TimeoutError:
    print("time budget reached",flush=True)
finally:
    print("stats: ordered power pairs, labeled nonzero slices, mixed, nonzero signature pairs,",
          "interior triples on signature pairs, maximum component mode gap",flush=True)
    tmp.cleanup()
```
