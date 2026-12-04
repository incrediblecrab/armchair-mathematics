```python
from ctypes import CDLL, c_int, c_void_p
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import numpy as np

ends = {79:8542, 81:11256, 83:9995, 85:9134, 87:13809, 88:8367,
        89:12481, 91:11667, 92:9972, 93:17101, 94:10845, 95:12999, 96:8866}

# Independently verify every infinite-tail cutoff with rational inequalities.
def atan_bounds(q):
    lo = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(32))
    return lo, lo + F(1,65*q**65)

a,b = atan_bounds(5)
c,d = atan_bounds(239)
D = 10**30
p0 = int(D*(16*a-4*d))
assert p0 == int(D*(16*b-4*c))
Q = 1 << 512

def ceildiv(a,b):
    return -(-a//b)

def chord(m,j):
    if 2*j == m:
        return 2*Q, 2*Q
    x = F(p0*j,D*m)
    term = x
    s = F(0)
    for k in range(18):
        s += term
        term *= -x*x / ((2*k+2)*(2*k+3))
    # s ends on a negative term. Sine is 1-Lipschitz and the argument
    # pi*j/m differs from x by less than 1/D.
    lo,hi = 2*Q*(s-F(1,D)), 2*Q*(s+term+F(1,D))
    return lo.numerator//lo.denominator, ceildiv(hi.numerator,hi.denominator)

def powup(a,n):
    b = Q
    while n:
        if n&1:
            b = ceildiv(b*a,Q)
        n //= 2
        if n:
            a = ceildiv(a*a,Q)
    return b

cases = isolated = 0
for m in range(2,97):
    chords = [(0,0)]+[chord(m,j) for j in range(1,m//2+1)]
    def idx(j):
        return min(j%m,(-j)%m)
    def cc(j):
        return chords[idx(j)]
    orbs = {}
    for j in range(1,m):
        orbs.setdefault(gcd(j,m),[]).append(j)
    peak = {g:max(map(idx,v)) for g,v in orbs.items()}
    for g,v in orbs.items():
        cases += 1
        r = peak[g]
        first_n = ends[m]+1 if m in ends and r==(m-1)//2 else 8193
        N = first_n-3
        S = sorted((j for j in range(1,m) if peak[gcd(j,m)]<=r),
                   key=lambda j:(-idx(j),j))
        top,tail = S[:4],S[4:]
        if not tail:
            isolated += 1
            continue
        bs = []
        for i in top:
            if gcd(i,m)!=g:
                continue
            roots = [j for j in top if j!=i]
            den = prod(cc(i-j)[0] for j in roots)
            total = 0
            for t in tail:
                assert idx(t)<=idx(i)
                ratio = min(Q,ceildiv(Q*cc(t)[1],cc(i)[0]))
                num = m*prod(cc(t-j)[1] for j in roots)*powup(ratio,N)
                total += ceildiv(num,2*den)
            bs.append(total)
        p = 1
        for k,bound in enumerate(sorted(bs),1):
            p *= bound
            rem = len(v)-k
            if p*p*m**(2*rem) < Q**(2*k)*(4*rem)**rem:
                break
        else:
            raise AssertionError(("uncertified cutoff",m,r,first_n))
print("Integer-certified cutoff cases, including exact isolation:",cases,isolated,
      "finite period/dimension pairs:",sum(x-8192 for x in ends.values()),flush=True)

# Finish uniform modular coverage. Use 19 rather than 17: 17 divides
# period 85, making short period-17 vectors invisible modulo 17^126.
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

def folded(m,N,M):
    def mul(a,b):
        c = [0]*(2*m)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j] += x*y
        return [(c[i]+c[m+i])%M for i in range(m)]
    a,b = [1]+[0]*(m-1),[1,-1]+[0]*(m-2)
    while N:
        if N&1:
            a = mul(a,b)
        N //= 2
        if N:
            b = mul(b,b)
    return a

def solve(red,C,sign,p):
    d = C.shape[1]
    B = np.eye(d,dtype=np.int64)
    mod,block = 1,p**3
    for _ in range(42):
        nxt = mod*block
        S = B.astype(object) @ (C%nxt).T
        assert not np.any(S%mod)
        V = np.asarray((S//mod)%block,dtype=np.int64)
        a = next(j for j in range(d) if V[j,0]%p)
        dets = V[a,0]*V[:,1]-V[a,1]*V[:,0]
        b = next(j for j in range(d) if dets[j]%p)
        inv = pow(int(dets[b]),-1,block)
        x = ((V[:,0]*V[b,1]-V[:,1]*V[b,0])*inv+block//2)%block-block//2
        y = ((V[:,1]*V[a,0]-V[:,0]*V[a,1])*inv+block//2)%block-block//2
        A,D = B[a].copy(),B[b].copy()
        assert int(np.max(np.abs(B))) < (1<<61)//(2*block+1)
        B -= x[:,None]*A+y[:,None]*D
        B[a],B[b] = block*A,block*D
        saved = B.copy()
        if red(d,B.ctypes.data,0):
            B = saved
            assert not red(d,B.ctypes.data,1)
        mod = nxt
    E = B.astype(object)
    assert not np.any((E @ C.T)%mod)
    G = (E @ E.T).tolist()
    last,cap = 1,None
    for i in range(d):
        v = G[i][i]
        assert v>0
        w = (v-1)//last
        cap = w if cap is None else min(cap,w)
        for j in range(i+1,d):
            for k in range(j,d):
                G[k][j] = G[j][k] = (v*G[j][k]-G[i][j]*G[i][k])//last
        last = v
    assert last == mod**4
    return ((cap//(d*(4 if sign==1 else 1))).bit_length()-1)//2

def cover(red,m):
    p,n,end = 19,8193,ends[m]
    M = p**126
    a = folded(m,n-3,M)
    shifts = []
    while n<=end:
        R = lambda j:(n-j)%m
        reps = [j for j in range(m) if j<=R(j)]
        spans = []
        for sign in (1,-1):
            js = reps[1:] if sign==1 else [j for j in reps if j!=R(j)]
            C = np.array([[(a[(j-i)%m]+(sign*a[(R(j)-i)%m] if j!=R(j) else 0))%M
                           for j in js] for i in (0,1)],dtype=object)
            spans.append(solve(red,C,sign,p))
        e = min(spans)
        assert e>=0,(m,n,spans)
        shifts.append(e)
        for _ in range(e+1):
            a = [(v-a[j-1])%M for j,v in enumerate(a)]
        n += e+1
    assert a == folded(m,n-3,M)
    print("period, certified n range, kernel pairs, min/max shift:",
          m,(8193,end),len(shifts),(min(shifts),max(shifts)),flush=True)
    return len(shifts)

with TemporaryDirectory() as tmp:
    f = Path(tmp)/"lift.cpp"
    f.write_text(src)
    lib = str(Path(tmp)/"lift.so")
    run(["g++","-O3","-shared","-fPIC",str(f),"-o",lib],check=True)
    red = CDLL(lib).reduce
    red.argtypes = [c_int,c_void_p,c_int]
    red.restype = c_int
    prior = sum([296,230,194,42,513,155,267,16,16,146,88])
    print("Total certified kernel pairs:",prior+sum(cover(red,m) for m in (85,88,92)))
```
