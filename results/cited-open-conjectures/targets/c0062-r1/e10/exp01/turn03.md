```python
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
N = 13

@cache
def parts(n, cap=13):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(1,min(cap,n)+1) for p in parts(n-i,i))

@cache
def hooks(p):
    return {(i,j):(v-1-j,1+sum(w>j for w in p[i+1:]))
            for i,v in enumerate(p) for j in range(v)}

@cache
def c(p):
    return Counter(hooks(p).values())

@cache
def strip(p,v):
    return len(p)<=len(v) and all(0<=w-(p[i] if i<len(p) else 0)<=1
                                  for i,w in enumerate(v))

def ratio(l,p,v):
    f=c(l).copy()
    f.subtract(c(v))
    rows={i for i,w in enumerate(v) if w!=(p[i] if i<len(p) else 0)}
    cols={v[i]-1 for i in rows}
    for (i,j),(a,b) in hooks(p).items():
        if j in cols and i not in rows:
            A,B=hooks(v)[i,j]
            f.update([(A,B),(a+1,b-1)])
            f.subtract([(A+1,B-1),(a,b)])
    return f

@cache
def gauss(n,r):
    assert 0<=r<=n
    if r in (0,n): return (1,)
    x,y=gauss(n-1,r),gauss(n-1,r-1)
    z=[0]*(r*(n-r)+1)
    for i,a in enumerate(x):z[i]+=a
    for i,a in enumerate(y):z[i+n-r]+=a
    return tuple(z)

@cache
def hl(p,v):
    g=[1]
    for j in set(v):
        y=gauss(v.count(j),sum(w>=j for w in v)-sum(w>=j for w in p))
        z=[0]*(len(g)+len(y)-1)
        for i,b in enumerate(y):
            for h,a in enumerate(g):z[i+h]+=a*b
        g=z
    return tuple(g)

def mag(X):
    return max(abs(int(X.min())),abs(int(X.max())))

def safe(X,bound):
    return X.astype(object) if X.dtype!=object and bound>=2**62 else X

def product_bins(X,f):
    fs=list(f.elements())
    I,J=X.shape[1:]
    X=safe(X,mag(X)<<len(fs))
    Y=np.zeros((len(X),I+sum(a for a,b in fs),J+sum(b for a,b in fs)),dtype=X.dtype)
    Y[:,:I,:J]=X
    for a,b in fs:
        Y[:,a:a+I,b:b+J]-=Y[:,:I,:J]
        I+=a
        J+=b
    return Y

def divide_bin(X,a,b):
    _,I,J=X.shape
    M=min(I//a if a else I+J,J//b if b else I+J)
    X=safe(X,mag(X)<<M.bit_length())
    u,v=a,b
    while u<I and v<J:
        X[:,u:,v:]+=X[:,:I-u,:J-v]
        u*=2
        v*=2
    if a: assert not np.any(X[:,I-a:,:])
    if b: assert not np.any(X[:,:,J-b:])
    return X[:,:I-a,:J-b]

def build():
    data={():np.ones((1,1,1),dtype=np.int64)}
    for n in range(1,14):
        P=parts(n)
        row={}
        for idx,l in enumerate(P):
            p=tuple(w-1 for w in l if w>1)
            X=data[p]
            E=[(i,j,hl(m,v)) for i,m in enumerate(parts(sum(p))[:len(X)])
               if X[i].any() for j,v in enumerate(P) if strip(m,v)]
            assert max(j for i,j,g in E)<=idx
            T=max(len(g) for i,j,g in E)-1
            X=safe(X,mag(X)*sum(sum(g) for i,j,g in E))
            H=np.zeros((idx+1,X.shape[1],X.shape[2]+T),dtype=X.dtype)
            for i,j,g in E:
                for s,w in enumerate(g):H[j,:,s:s+X.shape[2]]+=w*X[i]
            w=c(l).copy()
            w.subtract(c(p))
            terms=[(1,H,w)]+[(-1,row[v],ratio(l,p,v)) for v in P[:idx] if strip(p,v)]
            assert not any(ratio(l,p,l).values())
            D=Counter()
            for s,X,w in terms:D |= -w
            arr=[]
            for s,X,w in terms:
                f=D.copy()
                f.update(w)
                assert not (-f)
                arr.append((s,product_bins(X,+f)))
            I=max(Y.shape[1] for s,Y in arr)
            J=max(Y.shape[2] for s,Y in arr)
            big=any(Y.dtype==object for s,Y in arr) or sum(mag(Y) for s,Y in arr)>=2**62
            V=np.zeros((idx+1,I,J),dtype=object if big else np.int64)
            for s,Y in arr:
                sl=V[:len(Y),:Y.shape[1],:Y.shape[2]]
                if s==1:sl+=Y
                else:sl-=Y
            for a,b in D.elements():V=divide_bin(V,a,b)
            q=np.flatnonzero(np.any(V,axis=(0,2)))
            t=np.flatnonzero(np.any(V,axis=(0,1)))
            V=V[:,:q[-1]+1,:t[-1]+1]
            if V.dtype==object and mag(V)<2**62: V=V.astype(np.int64)
            diag=product_bins(np.ones((1,1,1),dtype=np.int64),c(l))[0]
            assert np.array_equal(V[idx,:diag.shape[0],:diag.shape[1]],diag)
            assert np.count_nonzero(V[idx])==np.count_nonzero(diag)
            row[l]=np.ascontiguousarray(V)
        data.update(row)
    print("Pieri complete",len(row),"sources, seconds",round(time.monotonic()-start,2),flush=True)
    return row

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <vector>
using Z=__int128_t;
using V=std::vector<Z>;
static inline Z add(Z a,Z b){Z c;if(__builtin_add_overflow(a,b,&c))throw std::overflow_error("add");return c;}
static inline Z sub(Z a,Z b){Z c;if(__builtin_sub_overflow(a,b,&c))throw std::overflow_error("sub");return c;}
static std::string dec(Z x){
    if(!x)return "0";
    bool neg=x<0;
    __uint128_t v=neg?-(__uint128_t)x:(__uint128_t)x;
    std::string s;while(v){s.push_back('0'+v%10);v/=10;}
    if(neg)s+='-';std::reverse(s.begin(),s.end());return s;
}
struct Term{int i,j;int64_t b;};
extern "C" int audit(int I,int L,const int64_t *B,int arm,int nm,int64_t *z,char *msg){
 try{
    constexpr int n=13;
    std::vector<Term> terms;
    for(int i=0;i<=I;i++)for(int j=0;j<=L;j++)
        if(B[i*(L+1)+j])terms.push_back({i,j,B[i*(L+1)+j]});
    ++z[0];
    std::array<V,n> samples;
    for(int k=1;k<=L+n;k++){
        V x(std::max(I*k+L+1,(I+1)*k));
        for(auto e:terms)x[e.i*k+e.j]=add(x[e.i*k+e.j],e.b);
        int D=int(x.size())-1;while(D>=0&&!x[D])--D;
        for(int p=0;p<n;p++){
            Z s=0;for(int j=0;j<=D;j++){s=add(s,x[j]);x[j]=s;}
        }
        for(int j=std::max(0,D-n+1);j<=D;j++)
            if(x[j])throw std::runtime_error("nonzero division remainder at k="+std::to_string(k));
        if(k<=L){
            ++z[1];
            int lo=0,hi=D-n;while(lo<=hi&&!x[lo])++lo;
            if(hi!=arm*k+nm || hi<0 || x[hi]!=1)++z[13];
            for(int j=lo;j<=hi;j++){
                if(x[j]>0)++z[2];else if(!x[j])++z[3];
            }
        }
        for(int j=0;j<=D-n;j++)if(x[j]<0){
            ++z[k<=L?4:12];
            if(!*msg)std::snprintf(msg,500,"actual k=%d d=%d value=%s",k,j,dec(x[j]).c_str());
        }
        if(k>L)samples[k-L-1]=std::move(x);
    }
    auto record=[&](Z x,bool mixed,int h,int r,int a,int b){
        ++z[mixed?8:7];if(x>0)++z[9];
        if(x<0){
            ++z[10];
            if(!*msg)std::snprintf(msg,500,"Newton mixed=%d h=%d r=%d a=%d b=%d value=%s",
                                   (int)mixed,h,r,a,b,dec(x).c_str());
        }
        if(mixed&&h==I&&x)++z[11];
    };
    for(int h=0;h<=I;h++){
        for(int r=0;r<L;r++){
            ++z[5];
            std::array<Z,n>x;
            for(int s=0;s<n;s++)x[s]=samples[s][h*(L+1+s)+r];
            for(int a=0;a<n;a++){
                record(x[0],false,h,r,a,0);
                for(int s=0;s<n-1-a;s++)x[s]=sub(x[s+1],x[s]);
            }
        }
        ++z[6];Z g[n][n];
        for(int u=0;u<n;u++)for(int v=0;u+v<n;v++)
            g[u][v]=samples[u+v][h*(L+1+u+v)+L+u];
        for(int a=0;a<n;a++){
            std::array<Z,n>x;
            for(int v=0;v<n-a;v++)x[v]=g[0][v];
            for(int b=0;b<n-a;b++){
                record(x[0],true,h,L,a,b);
                for(int v=0;v<n-1-a-b;v++)x[v]=sub(x[v+1],x[v]);
            }
            for(int u=0;u<n-1-a;u++)for(int v=0;u+v<n-1-a;v++)
                g[u][v]=sub(g[u+1][v],g[u][v]);
        }
    }
    return 0;
 }catch(const std::exception &e){std::snprintf(msg,500,"%s",e.what());return 1;}
}
'''
names=("strict","small quotients","small positives","small internal zeros","small negatives",
       "fixed-r chambers","mixed chambers","fixed-r differences","mixed differences",
       "positive differences","negative differences","nonzero tail differences",
       "large-sample negatives","small top-degree or monicity mismatches")
def main():
    rows=build()
    P=parts(13)
    with tempfile.TemporaryDirectory(prefix="hl13-audit-") as tmp:
        tmp=Path(tmp)
        (tmp/"a.cpp").write_text(cpp)
        subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                        str(tmp/"a.cpp"),"-o",str(tmp/"a.so")],check=True)
        audit=ct.CDLL(str(tmp/"a.so")).audit
        ptr=ct.POINTER(ct.c_int64)
        audit.argtypes=[ct.c_int,ct.c_int,ptr,ct.c_int,ct.c_int,ptr,ct.POINTER(ct.c_char)]
        audit.restype=ct.c_int
        z=np.zeros(len(names),dtype=np.int64)
        bound=[0,0]
        notes=[]
        for j,l in enumerate(P):
            for m,X in zip(P[:j],rows[l][:j]):
                ii,jj=np.nonzero(X)
                dom=all(sum(m[:s])<=sum(l[:s]) for s in range(1,len(m)+1))
                assert bool(len(ii))==dom
                if not dom:continue
                I,L=int(max(ii)),int(max(jj))
                bound=[max(bound[0],I),max(bound[1],L)]
                B=np.ascontiguousarray(X[:I+1,:L+1],dtype=np.int64)
                assert np.array_equal(B,X[:I+1,:L+1])
                msg=ct.create_string_buffer(512)
                code=audit(I,L,B.ctypes.data_as(ptr),sum(w*(w-1)//2 for w in l),
                           sum(i*w for i,w in enumerate(m)),z.ctypes.data_as(ptr),msg)
                if code: raise RuntimeError((l,m,msg.value))
                if msg.value:
                    notes.append((l,m,msg.value.decode()))
                    if len(notes)<=5:print("flag",notes[-1],flush=True)
                if l==(5,4,3,1) and m==(4,3,2,2,1,1):
                    terms=[(int(i),int(jj_),int(B[i,jj_])) for i,jj_ in zip(ii,jj)]
                    def coeff(k):
                        return sum(w*comb(12+(6-i)*k-b,12) for i,b,w in terms if (6-i)*k>=b)
                    a=[coeff(k) for k in range(L+1,L+14)]
                    dif=[]
                    while a:
                        dif.append(a[0])
                        a=[v-u for u,v in zip(a,a[1:])]
                    k=1009
                    assert coeff(k)==sum(w*comb(k-L-1,s) for s,w in enumerate(dif))
                    print("sample [t^(6k)]",l,m,"I,L",I,L,"base",L+1,
                          "Newton",dif,"k=1009",coeff(k),flush=True)
            if j%20==0:print("completed source",j,"pairs",int(z[0]),"seconds",
                              round(time.monotonic()-start,1),flush=True)
        print("max (I,L)",bound,"flagged pairs",len(notes))
        print(dict(zip(names,map(int,z))),flush=True)
main()
```
