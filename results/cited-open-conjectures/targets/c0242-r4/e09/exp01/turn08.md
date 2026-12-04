```python
from ctypes import CDLL, c_int, c_void_p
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
template<class F> int lll(int d,L* B){
    F u[50][50]={},s[50]={},v[50][50]={};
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
            F c=u[i][k];u[i][k]=u[i][k-1]-a*c;u[i][k-1]=c+b*u[i][k];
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

def folded(m, N, Q):
    def mul(a, b):
        c = [0]*(2*m)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j] += x*y
        return [(c[i]+c[m+i])%Q for i in range(m)]
    a, b = [1]+[0]*(m-1), [1,-1]+[0]*(m-2)
    while N:
        if N & 1:
            a = mul(a,b)
        N //= 2
        if N:
            b = mul(b,b)
    return a

def solve(red, C, sign):
    p, stages = 17, 42
    block = p**3
    d = C.shape[1]
    B = np.eye(d,dtype=np.int64)
    mod = 1
    for _ in range(stages):
        nxt = mod*block
        S = B.astype(object) @ (C%nxt).T
        assert not np.any(S%mod)
        V = np.asarray((S//mod)%block,dtype=np.int64)
        a = next(j for j in range(d) if V[j,0]%p)
        dets = V[a,0]*V[:,1] - V[a,1]*V[:,0]
        b = next(j for j in range(d) if dets[j]%p)
        inv = pow(int(dets[b]),-1,block)
        x = ((V[:,0]*V[b,1]-V[:,1]*V[b,0])*inv+block//2)%block-block//2
        y = ((V[:,1]*V[a,0]-V[:,0]*V[a,1])*inv+block//2)%block-block//2
        A,D = B[a].copy(), B[b].copy()
        assert int(np.max(np.abs(B))) < (1<<61)//(2*block+1)
        B -= x[:,None]*A+y[:,None]*D
        B[a], B[b] = block*A, block*D
        saved = B.copy()
        if red(d,B.ctypes.data,0):
            B = saved
            assert not red(d,B.ctypes.data,1)
        mod = nxt

    E = B.astype(object)
    assert not np.any((E @ C.T)%mod)
    G = (E @ E.T).tolist()
    last, cap = 1, None
    for i in range(d):
        v = G[i][i]
        assert v > 0
        # The largest integer strictly below this squared GS length.
        w = (v-1)//last
        cap = w if cap is None else min(cap,w)
        for j in range(i+1,d):
            for k in range(j,d):
                G[k][j] = G[j][k] = (v*G[j][k]-G[i][j]*G[i][k])//last
        last = v
    assert last == mod**4
    u = cap//(d*(4 if sign==1 else 1))
    return (u.bit_length()-1)//2

def cover(red,m,first,last):
    Q = 17**126
    n = first
    a = folded(m,n-3,Q)
    start = monotonic()
    shifts = []
    while n <= last:
        R = lambda j: (n-j)%m
        reps = [j for j in range(m) if j<=R(j)]
        spans = []
        for sign in (1,-1):
            js = reps[1:] if sign==1 else [j for j in reps if j!=R(j)]
            C = np.array([[(a[(j-i)%m]+(sign*a[(R(j)-i)%m] if j!=R(j) else 0))%Q
                           for j in js] for i in (0,1)],dtype=object)
            spans.append(solve(red,C,sign))
        e = min(spans)
        assert e >= 0,(m,n,spans)
        shifts.append(e)
        for _ in range(e+1):
            a = [(v-a[j-1])%Q for j,v in enumerate(a)]
        n += e+1
    assert a == folded(m,n-3,Q)
    print("m, certified n interval, kernel pairs, min/max shift, seconds:",
          m,(first,last),len(shifts),(min(shifts),max(shifts)),
          round(monotonic()-start,2),flush=True)
    return len(shifts)

with TemporaryDirectory() as tmp:
    f = Path(tmp)/"lift.cpp"
    f.write_text(src)
    lib = str(Path(tmp)/"lift.so")
    run(["g++","-O3","-shared","-fPIC",str(f),"-o",lib],check=True)
    red = CDLL(lib).reduce
    red.argtypes = [c_int,c_void_p,c_int]
    red.restype = c_int
    # Finish the interrupted period first. Independently cover even the periods
    # already excluded by the auxiliary Fourier/reflection tests.
    todo = [(95,12730,12999),(79,8193,8542),(81,8193,11256),
            (83,8193,9995),(85,8193,9134),(88,8193,8367),(92,8193,9972)]
    count = sum(cover(red,*case) for case in todo)
    previous = sum([296,230,194,42,513,155,267])
    print("turn 7+8 kernel pairs:", previous+count)
    print("turn 7+8 period/dimension pairs:",
          sum(b-a+1 for _,a,b in todo)
          +sum(b-8192 for b in (13809,12481,11667,8866,17101,10845,12729)))
```
