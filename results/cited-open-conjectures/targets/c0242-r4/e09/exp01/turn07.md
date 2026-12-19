```python
from ctypes import CDLL, c_int, c_void_p
from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
import numpy as np

src = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
using L=int64_t;
constexpr int D=50;

template<class F> int lll(int d,L* B){
    F u[D][D]={},s[D]={},v[D][D]={};
    for(int i=0;i<d;i++){
        for(int j=0;j<d;j++)v[i][j]=B[d*i+j];
        for(int k=0;k<i;k++){
            F a=0;
            for(int j=0;j<d;j++)a+=v[i][j]*v[k][j];
            u[i][k]=a/s[k];
            for(int j=0;j<d;j++)v[i][j]-=u[i][k]*v[k][j];
        }
        for(int j=0;j<d;j++)s[i]+=v[i][j]*v[i][j];
        if(!(s[i]>0))return 1;
    }
    for(int k=1,steps=0;k<d;){
        if(++steps>100000)return 2;
        for(int j=k-1;j>=0;j--){
            F f=std::round(u[k][j]);
            if(!f)continue;
            if(!(std::abs(f)<1e10))return 3;
            L q=(L)f;
            for(int i=0;i<d;i++){
                __int128 z=(__int128)B[k*d+i]-(__int128)q*B[j*d+i];
                if(z>=((__int128)1<<61)||z<=-((__int128)1<<61))return 4;
                B[k*d+i]=(L)z;
            }
            u[k][j]-=q;
            for(int i=0;i<j;i++)u[k][i]-=q*u[j][i];
        }
        F a=u[k][k-1],t=s[k]+a*a*s[k-1];
        if(t>=F(.85)*s[k-1]){++k;continue;}
        if(!(t>0))return 5;
        F b=a*s[k-1]/t;
        s[k]*=s[k-1]/t;s[k-1]=t;u[k][k-1]=b;
        for(int j=0;j<k-1;j++)std::swap(u[k][j],u[k-1][j]);
        for(int i=k+1;i<d;i++){
            F c=u[i][k];
            u[i][k]=u[i][k-1]-a*c;
            u[i][k-1]=c+b*u[i][k];
        }
        for(int j=0;j<d;j++)std::swap(B[k*d+j],B[(k-1)*d+j]);
        k=std::max(1,k-1);
    }
    return 0;
}
extern "C" int reduce(int d,L* B,int prec){
    return prec?lll<long double>(d,B):lll<double>(d,B);
}
"""

def folded(m,N,Q):
    def mul(a,b):
        c=[0]*(2*m)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j]+=x*y
        return [(c[i]+c[i+m])%Q for i in range(m)]
    a=[1]+[0]*(m-1)
    b=[1,-1]+[0]*(m-2)
    while N:
        if N&1:a=mul(a,b)
        N//=2
        if N:b=mul(b,b)
    return a

def solve(red,C,p,stages):
    C=np.array(C,dtype=object)
    d=C.shape[1]
    B=np.eye(d,dtype=np.int64)
    mod=1
    block=p**3
    for _ in range(stages):
        nxt=mod*block
        S=(B.astype(object) @ (C%nxt).T)
        assert not np.any(S%mod)
        V=np.asarray((S//mod)%block,dtype=np.int64)
        a=next(j for j in range(d) if V[j,0]%p)
        dets=V[a,0]*V[:,1]-V[a,1]*V[:,0]
        b=next(j for j in range(d) if dets[j]%p)
        inv=pow(int(dets[b]),-1,block)
        x=((V[:,0]*V[b,1]-V[:,1]*V[b,0])*inv+block//2)%block-block//2
        y=((V[:,1]*V[a,0]-V[:,0]*V[a,1])*inv+block//2)%block-block//2
        A,D=B[a].copy(),B[b].copy()
        assert int(np.max(np.abs(B))) < (1<<61)//(2*block+1)
        B-=x[:,None]*A+y[:,None]*D
        B[a]=block*A;B[b]=block*D
        saved=B.copy()
        if red(d,B.ctypes.data,0):
            B=saved
            assert not red(d,B.ctypes.data,1)
        mod=nxt

    # These two checks certify the FULL modular kernel. The pivot minor
    # modulo p shows its index is mod^2. LLL success alone is never used.
    assert not np.any((B.astype(object) @ C.T)%mod)
    G=(B.astype(object) @ B.T.astype(object)).tolist()
    last=1
    lower=None
    for i in range(d):
        v=G[i][i]
        assert v>0
        q=Fraction(v,last)
        lower=q if lower is None else min(lower,q)
        for j in range(i+1,d):
            for k in range(j,d):
                G[k][j]=G[j][k]=(v*G[j][k]-G[i][j]*G[i][k])//last
        last=v
    assert last==mod**4
    return lower

def cover(red,m,first,last,deadline):
    p,stages=17,42
    Q=p**(3*stages)
    n=first
    a=folded(m,n-3,Q)
    start=monotonic()
    count=0
    shortest=10**9
    longest=-1
    while n<=last and monotonic()<deadline:
        R=lambda j:(n-j)%m
        reps=[j for j in range(m) if j<=R(j)]
        spans=[]
        for sign in (1,-1):
            js=reps[1:] if sign==1 else [j for j in reps if j!=R(j)]
            C=[[(a[(j-i)%m]+(sign*a[(R(j)-i)%m] if j!=R(j) else 0))%Q
                for j in js] for i in (0,1)]
            lower=solve(red,C,p,stages)
            e=-1
            while len(js)*(4 if sign==1 else 1)*4**(e+1)<lower:e+=1
            spans.append(e)
        e=min(spans)
        assert e>=0,(m,n,spans)
        shortest=min(shortest,e)
        longest=max(longest,e)
        count+=1
        # A hit at n+j would put (1-S)^j b in this kernel. Its
        # oscillation is <=2^j. The reflected difference has entries
        # <=2^j in absolute value; the anchored sum has entries <=2^(j+1).
        # Thus both short vectors must vanish, forcing b constant.
        step=e+1
        n+=step
        if n<=last:
            for _ in range(step):
                a=[(v-a[i-1])%Q for i,v in enumerate(a)]
    print("m, certified inclusive n interval, kernel pairs, min/max forward shift, seconds:",
          m,(first,min(n-1,last)),count,(shortest,longest),round(monotonic()-start,2),
          flush=True)
    return n

with TemporaryDirectory() as tmp:
    f=Path(tmp)/"lift.cpp";f.write_text(src)
    lib=str(Path(tmp)/"lift.so")
    run(["g++","-O3","-shared","-fPIC",str(f),"-o",lib],check=True)
    red=CDLL(lib).reduce
    red.argtypes=[c_int,c_void_p,c_int];red.restype=c_int
    deadline=monotonic()+278
    for m,end in [(87,13809),(89,12481),(91,11667),(96,8866),
                  (93,17101),(94,10845),(95,12999)]:
        nxt=cover(red,m,8193,end,deadline)
        if nxt<=end:
            print("resume at",m,nxt,flush=True)
            break
```
