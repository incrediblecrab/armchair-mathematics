```python
from ctypes import CDLL, c_int, c_void_p
from fractions import Fraction
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
import numpy as np

# Lift a folded modular kernel a few digits at a time, keeping its basis small.
# Floating-point LLL only proposes a basis: membership, full index and the
# shortest-vector lower bound are all verified with integer arithmetic.
src = r"""
#include <cmath>
#include <cstdint>
#include <algorithm>
using L=int64_t;
constexpr int D=50;
extern "C" int reduce(int d,L *B) {
    long double u[D][D]={},s[D]={},v[D][D]={};
    for(int i=0;i<d;i++){
        for(int j=0;j<d;j++)v[i][j]=B[d*i+j];
        for(int k=0;k<i;k++){
            long double a=0;
            for(int j=0;j<d;j++)a+=v[i][j]*v[k][j];
            u[i][k]=a/s[k];
            for(int j=0;j<d;j++)v[i][j]-=u[i][k]*v[k][j];
        }
        for(int j=0;j<d;j++)s[i]+=v[i][j]*v[i][j];
        if(!(s[i]>0))return 1;
    }
    int k=1,steps=0;
    while(k<d){
        if(++steps>100000)return 2;
        for(int j=k-1;j>=0;j--){
            long double fl=std::round(u[k][j]);
            if(!fl)continue;
            if(!(std::fabs(fl)<1e10L))return 3;
            L q=(L)fl;
            for(int i=0;i<d;i++){
                __int128 z=(__int128)B[k*d+i]-(__int128)q*B[j*d+i];
                if(z>=((__int128)1<<61)||z<=-((__int128)1<<61))return 4;
                B[k*d+i]=(L)z;
            }
            u[k][j]-=q;
            for(int i=0;i<j;i++)u[k][i]-=q*u[j][i];
        }
        long double a=u[k][k-1], t=s[k]+a*a*s[k-1];
        if(t>=0.85L*s[k-1]){
            ++k;
        }else{
            if(!(t>0))return 5;
            long double b=a*s[k-1]/t;
            s[k]*=s[k-1]/t;s[k-1]=t;
            u[k][k-1]=b;
            for(int j=0;j<k-1;j++)std::swap(u[k][j],u[k-1][j]);
            for(int i=k+1;i<d;i++){
                long double c=u[i][k];
                u[i][k]=u[i][k-1]-a*c;
                u[i][k-1]=c+b*u[i][k];
            }
            for(int i=0;i<d;i++)std::swap(B[k*d+i],B[(k-1)*d+i]);
            k=std::max(1,k-1);
        }
    }
    return 0;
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

def exact_gs(B,expected):
    G=(B.astype(object) @ B.T.astype(object)).tolist()
    G=[[int(a) for a in row] for row in G]
    last=1
    lower=None
    for i in range(len(G)):
        p=G[i][i]
        assert p>0
        q=Fraction(p,last)
        lower=q if lower is None else min(lower,q)
        for j in range(i+1,len(G)):
            for k in range(j,len(G)):
                G[k][j]=G[j][k]=(p*G[j][k]-G[i][j]*G[i][k])//last
        last=p
    assert last==expected**2
    return lower

def solve(red,C,p,stages):
    C=np.array(C,dtype=object)
    d=C.shape[1]
    B=np.eye(d,dtype=np.int64)
    mod=1
    block=p**2
    for t in range(stages):
        nxt=mod*block
        small=(B.astype(object) @ (C%nxt).T)
        assert not np.any(small%mod)
        V=np.asarray((small//mod)%block,dtype=np.int64)
        # Pivot with two independent rows modulo p, and project the other
        # generators to the lifted kernel; index grows by block^2.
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
        status=red(d,B.ctypes.data)
        if status:raise ArithmeticError(("LLL",status,t))
        mod=nxt
    assert not np.any((B.astype(object) @ C.T)%mod)
    return exact_gs(B,mod**2)

def trial(red,m,N,p=17,stages=58):
    Q=p**(2*stages)
    start=monotonic()
    a=folded(m,N,Q)
    R=lambda j:(N+3-j)%m
    reps=[j for j in range(m) if j<=R(j)]
    shifts=[]
    for sign in (1,-1):
        js=reps[1:] if sign==1 else [j for j in reps if j!=R(j)]
        C=[[(a[(j-i)%m]+(sign*a[(R(j)-i)%m] if j!=R(j) else 0))%Q
            for j in js] for i in (0,1)]
        lower=solve(red,C,p,stages)
        e=-1
        while len(js)*(4 if sign==1 else 1)*4**(e+1)<lower:e+=1
        shifts.append(e)
    print("period,base n,modulus bits,certified shifts (+,-),seconds:",
          m,N+3,Q.bit_length(),shifts,round(monotonic()-start,3),flush=True)
    return min(shifts)

with TemporaryDirectory() as tmp:
    f=Path(tmp)/"lift.cpp"; f.write_text(src)
    lib=str(Path(tmp)/"lift.so")
    run(["g++","-O3","-shared","-fPIC",str(f),"-o",lib],check=True)
    red=CDLL(lib).reduce
    red.argtypes=[c_int,c_void_p];red.restype=c_int
    for m in (87,89,91,93,94,95,96):
        trial(red,m,8190)
```
