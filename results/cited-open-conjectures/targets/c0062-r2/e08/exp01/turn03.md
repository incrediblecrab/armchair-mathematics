```python
import ctypes as ct
import hashlib
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, product
from pathlib import Path
import numpy as np

start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="size15_")
lib = Path(tmp.name) / "cert.so"
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#if __has_include(<boost/multiprecision/cpp_int.hpp>)
#include <boost/multiprecision/cpp_int.hpp>
#define WIDE 1
#endif
using namespace std;
using I=int64_t;
template<class W,int bits>
int check(const int32_t *a,int Q,int B,I *st,I *err){
    constexpr int n=15,r=14;
    const W cap=W(1)<<(bits-n-2),sign=W(1)<<(bits-1);
    vector<vector<W>> tab(r+3);
    vector<W> tmp;
    for(int k=1;k<=B+3+r;++k){
        int D=k*Q+B;
        vector<W>& x=k<B+1?tmp:tab[k-(B+1)];
        x.assign(D+1,0);
        for(int i=0;i<=Q;++i) for(int j=0;j<=B;++j)
            x[k*i+j]+=W(a[i*(B+1)+j]);
        for(int h=0;h<n;++h){
            W sum=0;
            for(W &v:x){sum+=v;v=sum;}
        }
        // Height bound certifies the integer identity by taking 15
        // backward differences: its residual is strictly below 2^bits.
        for(const W &v:x) if(v>=cap && v<=W(0)-cap) return 1;
        for(int d=max(0,D-n+1);d<=D;++d)
            if(x[d]!=0){err[0]=k;err[1]=d;return 2;}
        int first=-1,last=-1,positive=0;
        for(int d=0;d<=D-n;++d){
            if(x[d]>=sign){err[0]=k;err[1]=d;return 3;}
            if((k==2 || k==3) && x[d]!=0){
                if(first<0) first=d;
                last=d; ++positive;
            }
        }
        if(k<=B+2) ++st[0];
        if(k==2 || k==3){
            if(first<0){err[0]=k;return 6;}
            int off=k==2?3:6;
            st[off]+=positive;
            st[off+1]+=last-first+1-positive;
            st[off+2]+=(x[first]!=1 || x[last]!=1);
        }
    }
    for(int i=0;i<=Q;++i) for(int s=0;s<=B;++s){
        W z[r+1];
        for(int h=0;h<=r;++h) z[h]=tab[2+h][(B+3+h)*i+s];
        for(int h=0;h<=r;++h){
            if(z[0]>=sign){err[0]=i;err[1]=s;err[2]=h;return 4;}
            for(int j=0;j<r-h;++j) z[j]=z[j+1]-z[j];
        }
        ++st[1];
    }
    for(int i=0;i<Q;++i){
        W z[r+1][r+1],y[r+1];
        for(int u=0;u<=r;++u) for(int v=0;u+v<=r;++v)
            z[u][v]=tab[u+v][(B+1+u+v)*i+B+u];
        for(int p=0;p<=r;++p){
            for(int v=0;v<=r-p;++v) y[v]=z[0][v];
            for(int h=0;h<=r-p;++h){
                if(y[0]>=sign){err[0]=i;err[1]=p;err[2]=h;return 5;}
                for(int v=0;v<r-p-h;++v) y[v]=y[v+1]-y[v];
            }
            for(int u=0;u<r-p;++u) for(int v=0;u+v<r-p;++v)
                z[u][v]=z[u+1][v]-z[u][v];
        }
        ++st[2];
    }
    return 0;
}
extern "C" int cert(const int32_t *a,int Q,int B,I *st,I *err){
    fill(st,st+11,0);
    int ret=check<uint64_t,64>(a,Q,B,st,err);
    if(ret!=1) return ret;
    fill(st,st+11,0); st[9]=1;
    ret=check<unsigned __int128,128>(a,Q,B,st,err);
#ifdef WIDE
    if(ret==1){
        fill(st,st+11,0);st[10]=1;
        ret=check<boost::multiprecision::uint256_t,256>(a,Q,B,st,err);
    }
#endif
    return ret;
}
'''
subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                "-shared", "-fPIC", "-x", "c++", "-", "-o", str(lib)],
               input=cpp, text=True, check=True)
cert = ct.CDLL(str(lib)).cert
cert.argtypes = (np.ctypeslib.ndpointer(np.int32, 2, flags="C_CONTIGUOUS"),
                 ct.c_int, ct.c_int,
                 np.ctypeslib.ndpointer(np.int64, 1, flags="C_CONTIGUOUS"),
                 np.ctypeslib.ndpointer(np.int64, 1, flags="C_CONTIGUOUS"))
cert.restype = ct.c_int

N = 15
T = 1 << 128
@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(min(n,cap),0,-1) for p in parts(n-i,i))
P = [parts(n,n) for n in range(N+1)]
@cache
def pref(p):
    return tuple(accumulate(p))
def dom(l,m):
    return len(l)<=len(m) and all(x>=y for x,y in zip(pref(l),pref(m)))
def strict(l,m):
    return len(l)<len(m) and all(x>y for x,y in zip(pref(l),pref(m)[:-1]))
@cache
def hooks(l):
    return {(i,j):(v-j-1,sum(u>j for u in l[i+1:]))
            for i,v in enumerate(l) for j in range(v)}
@cache
def edges(l):
    hl=hooks(l)
    out=defaultdict(list)
    for vv in product(*(range(w,u+1) for u,w in zip(l,l[1:]+(0,)))):
        v=tuple(x for x in vv if x)
        r=sum(l)-sum(v)
        if not r: continue
        hv=hooks(v)
        C={j for i,j in hl if (i,j) not in hv}
        w=Counter((a,b+1) for a,b in hl.values())
        w.subtract((a,b+1) for a,b in hv.values())
        h=1
        for (i,j),(a,b) in hv.items():
            if l[i]!=v[i] and j not in C:
                A,B=hl[i,j]
                w[a,b+1]+=1; w[a+1,b]-=1
                w[A,B+1]-=1; w[A+1,B]+=1
                if not a:
                    assert A>0
                    h*=1-T**(b+1)
        out[r].append((v,+w,-w,h))
    return out
@cache
def group(l,r):
    E=edges(l)[r]
    den=Counter()
    for v,num,d,h in E: den |= d
    return tuple(den.elements()),tuple((v,tuple((num+(den-d)).elements()))
                                       for v,num,d,h in E)
def trim(x):
    while x and not x[-1]: x.pop()
    return x
def mul(x,a,b):
    s=128*b
    if not a: return [v-(v<<s) for v in x]
    y=x+[0]*a
    for j,v in enumerate(x): y[j+a]-=v<<s
    return y
def div(x,a,b):
    if not a:
        y=[]
        for v in x:
            u,r=divmod(v,1-T**b)
            assert not r
            y.append(u)
        return y
    assert len(x)>a
    for j in range(a,len(x)): x[j]+=x[j-a]<<(128*b)
    assert not any(x[-a:])
    del x[-a:]
    return x
@cache
def bias(d):
    return ((1<<(128*d))-1)//(T-1)<<62
def unpack(x):
    d=max(abs(v).bit_length() for v in x)//128+2
    z=bias(d)
    raw=b"".join((v+z).to_bytes(16*d,"little") for v in x)
    a=np.frombuffer(raw,dtype="<u8").reshape(len(x),d,2)
    assert not a[:,:,1].any() and a[:,:,0].max()<(1<<63)
    b=a[:,:,0].astype(np.int64)-(1<<62)
    nz=np.flatnonzero(b.any(axis=0))
    return b[:,:int(nz[-1])+1] if len(nz) else b[:1,:1]
def bound(a):
    return a.size*max(abs(int(a.min())),abs(int(a.max())))

H={():{():1}}
hnorm=1
for n in range(1,N+1):
    for l in P[n]:
        row={}
        for m in P[n]:
            if dom(l,m):
                z=sum(h*H[v].get(m[1:],0) for v,_,_,h in edges(l)[m[0]])
                row[m]=z
                hnorm=max(hnorm,bound(unpack([z])))
        assert row[l]==1
        H[l]=row
assert hnorm*(1+max(len(E) for l in H for E in edges(l).values())*2**N)<T

M={():{():[1]}}
norm=1
def monrow(l):
    row={}
    big=0
    c0=math.prod(1-T**(b+1) for a,b in hooks(l).values() if not a)
    for m in P[sum(l)]:
        if not dom(l,m): continue
        D,E=group(l,m[0])
        x=[]
        for v,F in E:
            p=M[v].get(m[1:])
            if p is None: continue
            for a,b in F: p=mul(p,a,b)
            if len(x)<len(p): x.extend([0]*(len(p)-len(x)))
            for j,u in enumerate(p): x[j]+=u
        trim(x)
        for a,b in D: x=div(x,a,b)
        assert x and x[0]==c0*H[l][m]
        s=bound(unpack(x))
        assert (s<<len(D))+sum(norm<<len(F) for v,F in E)<T
        big=max(big,s); row[m]=x
    return row,big

for n in range(1,15):
    for l in P[n]:
        M[l],s=monrow(l)
        norm=max(norm,s)
print("branch tables ready",round(time.monotonic()-start,1),flush=True)

total=np.zeros(11,dtype=np.int64)
pairs=nnz=0
flags=[]
digests=[hashlib.sha256(),hashlib.sha256()]
def spec(a,k):
    x=np.zeros(k*(a.shape[0]-1)+a.shape[1],dtype=np.int64)
    for i,r in enumerate(a): x[k*i:k*i+len(r)]+=r
    return x
def quotient(a,k):
    x=list(map(int,spec(a,k)))
    for _ in range(15): x=list(accumulate(x))
    assert not any(x[-15:])
    return x[:-15]
def coeff(a,k,d):
    return sum(int(v)*math.comb(d-k*i-j+14,14)
               for i,row in enumerate(a) for j,v in enumerate(row)
               if v and k*i+j<=d)
def show(i):
    print("through row",i,"entries",pairs,"monomials",nnz,"flags",len(flags),
          "finite/bands/gaps/positive2/holes2/end2/positive3/holes3/end3/wide128/wide256",
          total.tolist(),"elapsed",round(time.monotonic()-start,1),flush=True)

for i,l in enumerate(P[15]):
    R,mnorm=monrow(l)
    anorm=0
    for j,m in enumerate(P[15]):
        if m not in R: continue
        p=trim(R[m])
        assert p
        x=unpack(p)
        anorm=max(anorm,bound(x))
        if strict(l,m):
            assert x.min()>=-2**31 and x.max()<2**31
            a=np.ascontiguousarray(x,dtype=np.int32)
            Q,B=np.array(a.shape)-1
            assert (Q+1)*2**31<2**62
            st=np.zeros(11,dtype=np.int64); err=np.zeros(3,dtype=np.int64)
            ret=cert(a,Q,B,st,err)
            if ret:
                e=tuple(map(int,err))
                flags.append((i,j,ret,e))
                if len(flags)<=10:
                    print("flag",l,m,ret,e,
                          ("actual",coeff(a,e[0],e[1])) if ret==3 else "",
                          flush=True)
            else: total+=st
            pairs+=1; nnz+=int(np.count_nonzero(a))
            for k,hh in zip((2,3),digests):
                v=spec(a,k)
                assert len(v)<=512
                hh.update(v.astype("<i8").tobytes()+bytes(8*(512-len(v))))
            if l==(6,4,3,2) and m==(4,3,3,2,2,1):
                for k in (2,3):
                    v=quotient(a,k)
                    lo=next(d for d,c in enumerate(v) if c)
                    hi=max(d for d,c in enumerate(v) if c)
                    d=(lo+hi)//2
                    print("example",l,m,"k,lo,hi,d,c",k,lo,hi,d,v[d],flush=True)
        for v,h in H[m].items():
            if v==m: continue
            y=R[v]
            if len(y)<len(p): y.extend([0]*(len(p)-len(y)))
            for b,u in enumerate(p): y[b]-=h*u
    assert mnorm+len(P[15])*anorm*hnorm<T
    if i%10==0 or i==175: show(i)
    if time.monotonic()-start>281:
        show(i)
        break
print("last row",i,"flags",flags[:40], "digests",[h.hexdigest() for h in digests],flush=True)
tmp.cleanup()
```
