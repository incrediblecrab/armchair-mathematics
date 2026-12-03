```python
from collections import Counter
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import ctypes, subprocess, tempfile, time
import numpy as np
from scipy.signal import convolve2d

# Self-contained: no files from any earlier run are needed.
start = time.monotonic()
tmp = tempfile.TemporaryDirectory(dir=".")
wd = Path(tmp.name).resolve()
cpp = r'''
#include <cstdint>
#include <vector>
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using big=boost::multiprecision::cpp_int;
struct over{};
template<class T> T add(T x,T y){
    if constexpr(is_same_v<T,big>) return x+y;
    else { T z; if(__builtin_add_overflow(x,y,&z)) throw over{}; return z; }
}
template<class T> T sub(T x,T y){
    if constexpr(is_same_v<T,big>) return x-y;
    else { T z; if(__builtin_sub_overflow(x,y,&z)) throw over{}; return z; }
}
template<class T> bool diffs(T *v,int m){
    for(;m;m--){
        if(v[0]<0) return false;
        for(int j=0;j<m-1;j++) v[j]=sub(v[j+1],v[j]);
    }
    return true;
}
template<class T> int run(const int64_t *a,int I,int B,int n,int *why){
    vector<vector<T>> sample(n+2);
    for(int k=1;k<=B+n+2;k++){
        vector<T> f(k*I+B+1);
        for(int i=0;i<=I;i++) for(int b=0;b<=B;b++)
            f[k*i+b]=add(f[k*i+b],T(a[i*(B+1)+b]));
        for(int h=0;h<n;h++){
            T s=0;
            for(auto &c:f){s=add(s,c);c=s;}
            if(s!=0){why[0]=k;why[1]=h+1;return 1;}
        }
        for(int d=0;d<(int)f.size();d++)
            if(f[d]<0){why[0]=k;why[1]=d;return 2;}
        if(k>=B+1) sample[k-B-1].swap(f);
    }
    for(int i=0;i<=I;i++){
        for(int s=0;s<=B;s++){
            T line[14];
            for(int j=0;j<n;j++)
                line[j]=sample[j+2][(B+3+j)*i+s];
            if(!diffs(line,n)){why[0]=i;why[1]=s;return 3;}
        }
        if(i==I) break;
        T tri[14][14];
        for(int u=0;u<n;u++) for(int v=0;u+v<n;v++)
            tri[u][v]=sample[u+v][(B+1+u+v)*i+B+u];
        for(int p=0;p<n;p++){
            T line[14];
            copy(tri[0],tri[0]+n-p,line);
            if(!diffs(line,n-p)){why[0]=i;why[1]=p;return 4;}
            for(int u=0;u+1<n-p;u++) for(int v=0;u+v+1<n-p;v++)
                tri[u][v]=sub(tri[u+1][v],tri[u][v]);
        }
    }
    return 0;
}
extern "C" int cert(const int64_t *a,int I,int B,int n,int *why){
    try {return run<int64_t>(a,I,B,n,why);} catch(over){}
    try {return run<__int128>(a,I,B,n,why);} catch(over){}
    return run<big>(a,I,B,n,why);
}
'''
(wd/"cert.cpp").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(wd/"cert.cpp"),
                "-o",str(wd/"cert.so")],check=True)
cert=ctypes.CDLL(str(wd/"cert.so")).cert
cert.argtypes=[np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS"),
               ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int)]

@cache
def parts(n,m=14):
    if not n: return ((),)
    return tuple((v,)+z for v in range(min(n,m),0,-1) for z in parts(n-v,v))
@cache
def dom(x,y):
    return all(sum(x[:r])>=sum(y[:r]) for r in range(1,len(y)+1))
def cuts(x,y):
    return [r for r in range(1,len(y)) if sum(x[:r])==sum(y[:r])]
def split(x,y,r):
    w=x[r-1]
    return (tuple(v-w for v in x[:r] if v>w),tuple(v-w for v in y[:r] if v>w),
            x[r:],y[r:])
@cache
def cells(x):
    return {(i,j):(v-j-1,sum(u>j for u in x[i+1:])) for i,v in enumerate(x) for j in range(v)}
@cache
def hook(x):
    return Counter((a,l+1) for a,l in cells(x).values())
@cache
def strips(x):
    out={}
    for u in product(*(range((x+(0,))[i+1],v+1) for i,v in enumerate(x))):
        y=tuple(i for i in u if i)
        if y!=x: out.setdefault(sum(x)-sum(y),[]).append(y)
    return out

# Each list is a univariate polynomial in q over Z, at t=2^136.
# A balanced digit is unique: ||A||_1 <= p(n)(n!)^(5/2)4^n < 2^135.
BITS=136
T=1<<BITS
def trim(v):
    while v and not v[-1]: v.pop()
    return v
def times(v,a,b):
    if not a: return [z-(z<<(BITS*b)) for z in v]
    u=v+[0]*a
    for i,z in enumerate(v): u[i+a]-=z<<(BITS*b)
    return trim(u)
def divide(v,a,b):
    if not a:
        d=1-T**b
        q=[]
        for z in v:
            c,r=divmod(z,d)
            assert not r
            q.append(c)
        return trim(q)
    m=len(v)-a
    assert m>0
    q=v[:]
    for i in range(m): q[i+a]+=q[i]<<(BITS*b)
    assert not any(q[m:])
    return trim(q[:m])
@cache
def weights(x,h):
    data=[]
    den=Counter()
    for z in strips(x)[h]:
        xc,zc=cells(x),cells(z)
        new=xc.keys()-zc.keys()
        rr,cc={i for i,j in new},{j for i,j in new}
        f=Counter()
        for i,j in zc:
            if i not in rr or j in cc: continue
            for sh,sign in ((zc,1),(xc,-1)):
                a,l=sh[i,j]
                f[a,l+1]+=sign
                f[a+1,l]-=sign
        num=prod((1-T**b)**e for (a,b),e in f.items() if not a and e>0)
        div=prod((1-T**b)**(-e) for (a,b),e in f.items() if not a and e<0)
        hl,rem=divmod(num,div)
        assert not rem
        f.update(hook(x)); f.subtract(hook(z))
        den |= -f
        data.append((z,f,hl))
    return [(z,g+den,v) for z,g,v in data],den
def rows(x,H,J):
    P,R={},{}
    for y in parts(sum(x)):
        if not dom(x,y): continue
        data,den=weights(x,y[0])
        h=0
        j=[]
        for z,f,hz in data:
            u=y[1:]
            if u not in J[z]: continue
            h+=hz*H[z][u]
            v=J[z][u]
            for (a,b),e in f.items():
                for _ in range(e): v=times(v,a,b)
            if len(j)<len(v): j.extend([0]*(len(v)-len(j)))
            for i,c in enumerate(v): j[i]+=c
        trim(j)
        for (a,b),e in den.items():
            for _ in range(e): j=divide(j,a,b)
        assert j
        P[y],R[y]=h,j
    return P,R
@cache
def offset(s):
    return (T//2)*((T**s-1)//(T-1))
def digits(z):
    if not z: return []
    s=(z.bit_length()+BITS-1)//BITS+1
    raw=(z+offset(s)).to_bytes(17*s,"little")
    return trim([int.from_bytes(raw[i:i+17],"little")-T//2 for i in range(0,len(raw),17)])
def unpack(v):
    vv=[digits(c) for c in v]
    mat=np.zeros((len(vv),max(map(len,vv))),np.int64)
    for i,u in enumerate(vv): mat[i,:len(u)]=u
    return mat
def category(x,y):
    if cuts(x,y): return "prefix"
    if len(x)==len(y): return "column"
    w=x[0]
    z=tuple(w-v for v in reversed(x+(0,)*(len(y)-len(x))) if v<w)
    if sum(z)<=12: return "old complement"
    if sum(z)==13 and not (hook(z)-hook(x)): return "size-13 complement"
    return "direct"

needed=set()
for n in range(1,15):
    for x in parts(n):
        for y in parts(n):
            if dom(x,y):
                for r in cuts(x,y):
                    u,v,g,d=split(x,y,r)
                    needed.update(((u,v),(g,d)))

saved={((),()):np.ones((1,1),np.int64)}
H={():{():1}}
J={():{():[1]}}
checks=Counter()
categories=Counter()
stats=Counter()
failures=[]
why=(ctypes.c_int*2)()
for n in range(1,15):
    for ix,x in enumerate(reversed(parts(n))):
        H[x],jr=rows(x,H,J)
        if n<14: J[x]=jr
        rem={y:v.copy() for y,v in jr.items()}
        for y,v in rem.items():
            trim(v)
            assert v
            for z,h in H[y].items():
                if z==y: continue
                u=rem[z]
                if len(u)<len(v): u.extend([0]*(len(v)-len(u)))
                for i,c in enumerate(v): u[i]-=c*h
            if n<14 and (x,y) not in needed and not cuts(x,y): continue
            M=unpack(v)
            if (x,y) in needed: saved[x,y]=M
            for r in cuts(x,y):
                a,b,g,d=split(x,y,r)
                X,Y=saved[a,b],saved[g,d]
                hooks=[(aa,ll+1) for (i,j),(aa,ll) in cells(x).items()
                       if i<r and j<x[r-1]]
                bound=sum(abs(int(z)) for z in X.flat)*sum(abs(int(z)) for z in Y.flat)<<len(hooks)
                assert bound<2**63
                Z=convolve2d(X,Y)
                for aa,bb in hooks:
                    I,B=Z.shape
                    R=np.zeros((I+aa,B+bb),np.int64)
                    R[:I,:B]=Z
                    R[aa:,bb:]-=Z
                    Z=R
                assert np.array_equal(M,Z),(x,y,r)
                checks[n]+=1
            if n==14:
                cat=category(x,y)
                categories[cat]+=1
                stats["nonzero numerator monomials"]+=np.count_nonzero(M)
                if cat=="direct":
                    I,B=(s-1 for s in M.shape)
                    err=cert(M,I,B,n,why)
                    if err:
                        failures.append((x,y,err,tuple(why)))
                        if len(failures)<=8: print("failure",failures[-1],flush=True)
                    else:
                        stats["finite k through B+2"]+=B+2
                        stats["bands"]+=(I+1)*(B+1)
                        stats["gaps"]+=I
        if n==14 and ix%20==0:
            print("size 14 rows",ix+1,"elapsed",round(time.monotonic()-start,1),
                  "direct",categories["direct"],"failures",len(failures),flush=True)
    print("finished size",n,"prefix identities",checks[n],"elapsed",round(time.monotonic()-start,1),flush=True)
print("classification",dict(categories),"certificate counts",dict(stats),
      "failures",len(failures),failures[:8],flush=True)
tmp.cleanup()
```
