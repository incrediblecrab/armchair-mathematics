```python
import ctypes
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import permutations

import numpy as np
from sympy import prevprime

sys.set_int_max_str_digits(0)
t0 = time.monotonic()

# cap is the largest allowed shifted row coordinate x, or -1 for no cap.
# With this one-particle cutoff, the r-particle moment determinant, after
# removing z^(r(r-1)/2), counts shapes in an r by (cap+1-r) rectangle.
src = r"""
#include <algorithm>
#include <vector>
using namespace std;
using I = long long;
static int power(I a, int e, int p) {
    I v=1;
    for (; e; e>>=1,a=a*a%p) if(e&1) v=v*a%p;
    return int(v);
}
extern "C" void run(int N,int start,int first,int last,int cap,int p,int* out) {
    const int H=N+last-1;
    vector<int> f(H+1,1),g(H+1),a(H+1),b(H+1),ar(H+1),d(H+1),dr(H+1),br(H+1);
    for(int i=1;i<=H;++i) f[i]=I(f[i-1])*i%p;
    int inv=power(f[H],p-2,p);
    for(int i=H;i>=0;--i) {
        if(cap<0 || i<=cap) a[i]=I(inv)*inv%p;
        inv=I(inv)*i%p;
    }
    g[0]=1;
    for(int r=1;r<=last;++r) {
        int lim=H+1-r;
        int adeg=cap<0?lim:min(lim,r*(cap+1-r));
        if(r>=first) for(int n=start;n<=N;++n)
            *out++=n>adeg?0:I(a[n])*f[n]%p*f[n]%p;
        if(r==last) break;
        int gdeg=r==1?0:(cap<0?lim+1:min(lim+1,(r-1)*(cap+2-r)));
        int bdeg=cap<0?lim-1:min(lim-1,(r+1)*(cap-r));
        for(int i=0;i<=adeg;++i) {
            ar[H-i]=a[i];
            dr[H-i]=d[i]=I(i)*a[i]%p;
        }
        // z*g*b = a*theta^2(a) - theta(a)^2, theta=z*d/dz.
        // Pair u<v in the numerator: (v-u)^2=(u+v)^2-4uv.
        for(int n=0;n<=bdeg;++n) {
            int m=n+1,lo=max(0,m-adeg),hi=(m-1)/2;
            I s=0,t=0,q=0;
            for(int u=lo;u<=hi;++u) {
                s+=I(a[u])*ar[H-m+u];
                t+=I(d[u])*dr[H-m+u];
            }
            int top=min(n,gdeg);
            for(int u=1;u<=top;++u) q+=I(g[u])*br[H-n+u];
            I v=(I(m)*m*(s%p)-4*t-q)%p;
            br[H-n]=b[n]=int(v<0?v+p:v);
        }
        g.swap(a); a.swap(b);
    }
}
"""

with tempfile.TemporaryDirectory() as tmp:
    so = os.path.join(tmp, "moments.so")
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++11", "-shared",
                    "-fPIC", "-x", "c++", "-", "-o", so],
                   input=src, text=True, check=True)
    lib = ctypes.CDLL(so)
    native = lib.run
    native.argtypes = [ctypes.c_int]*6 + [np.ctypeslib.ndpointer(
        dtype=np.int32, ndim=2, flags="C_CONTIGUOUS")]
    native.restype = None

    def residues(n0, n1, j0, j1, cap, prime):
        out = np.empty((j1-j0+1, n1-n0+1), dtype=np.int32)
        native(n1, n0, j0, j1, cap, prime, out)
        return out

    def lis(w):
        ends = []
        for x in w:
            i = bisect_left(ends, x)
            if i == len(ends):
                ends.append(x)
            else:
                ends[i] = x
        return len(ends)

    p0 = int(prevprime(2**25))
    small = [[(lis(w), lis(tuple(reversed(w)))) for w in permutations(range(n))]
             for n in range(8)]
    for j in range(1, 7):
        for cap in (-1, 2*j-1):
            got = residues(0, 7, j, j, cap, p0)[0].tolist()
            want = [sum(a <= j and (cap < 0 or b <= j) for a,b in row)
                    for row in small]
            assert got == want, (j, cap, got, want)

    facts = [math.factorial(n) for n in range(641)]
    primes = []
    M = 1
    p = 2**25
    while M <= facts[640]:
        p = int(prevprime(p))
        primes.append((p, M, pow(M, -1, p)))
        M *= p

    def reconstruct(n0, n1, j0, j1, cap):
        vals = [0]*((n1-n0+1)*(j1-j0+1))
        for p, mod, inv in primes:
            res = residues(n0, n1, j0, j1, cap, p).ravel().tolist()
            vals = [v + mod*(((a-v)*inv) % p) for a,v in zip(res,vals)]
            if mod*p > facts[n1]:
                break
        assert mod*p > facts[n1]
        return {(n,j): vals[(j-j0)*(n1-n0+1)+n-n0]
                for j in range(j0,j1+1) for n in range(n0,n1+1)}

    rows = range(513, 641)
    C = reconstruct(513, 640, 30, 55, -1)
    h = {}
    for n in rows:
        assert all(0 <= C[n,j] <= C[n,j+1] <= facts[n] for j in range(30,55))
        h[n] = next(j for j in range(31,56) if 2*C[n,j] >= facts[n])
        assert 2*C[n,h[n]-1] < facts[n] and 30 <= h[n]-4 <= h[n]+3 <= 55
    print("CRT primes, product bits, 640! bits:", len(primes), M.bit_length(),
          facts[640].bit_length(), flush=True)
    print("Median h, first n, last n, row count:",
          [(j,min(ns),max(ns),len(ns)) for j in sorted(set(h.values()))
           if (ns := [n for n in rows if h[n]==j])], flush=True)

    S = {}
    for j in range(min(h.values())-4, max(h.values())+4):
        ns = [n for n in rows if h[n]-4 <= j <= h[n]+3]
        if ns:
            S.update(reconstruct(min(ns),max(ns),j,j,2*j-1))
            print("Square completed:", j, "elapsed seconds:",
                  round(time.monotonic()-t0,1), flush=True)

def gap(v):
    a,b,c = v
    return b*b-a*c

records = []
for n in rows:
    cs = {j:C[n,j] for j in range(h[n]-4,h[n]+4)}
    ss = {j:S[n,j] for j in cs}
    for j in cs:
        assert max(0,2*cs[j]-facts[n]) <= ss[j] <= cs[j]
    for k in range(h[n]-2,h[n]+3):
        js = (k-1,k,k+1)
        P = [cs[j]-cs[j-1] for j in js]
        X = [ss[j]-ss[j-1] for j in js]
        Y = [2*(cs[j]-cs[j-1])-(ss[j]-ss[j-1]) for j in js]
        assert min(X+Y) >= 0 and min(P) > 0
        dx,dy,dp = map(gap,(X,Y,P))
        cross = 2*X[1]*Y[1]-X[0]*Y[2]-Y[0]*X[2]
        W = dx+dy
        assert W+cross == 4*dp
        if dp < 0:
            print("COUNTEREXAMPLE n,k; actual LIS triple and integer gap:",
                  n,k,P,dp)
        records.append((n,k,k-h[n],dx,dy,cross,W,dp,P[1]))

sign = lambda x: (x>0)-(x<0)
print("Counts by sign (-1,0,+1):")
for col,name in [(3,"D(X)"),(4,"D(Y)"),(5,"cross"),(6,"within sum"),(7,"D(P)")]:
    c = Counter(sign(r[col]) for r in records)
    print(name, [c[s] for s in (-1,0,1)])

scale = 10**24
def extrema(label, seq):
    lo,hi = min(seq),max(seq)
    print(label, "min,max as (floor(10^24 * value), n, k):",
          [(v.numerator*scale//v.denominator,n,k) for v,n,k in (lo,hi)])

groups = [("all",records)]+[(str(d),[r for r in records if r[2]==d])
                            for d in range(-2,3)]
for label, group in groups:
    extrema(label+" D(P)/P_k^2",
            [(Fraction(r[7],r[8]**2),r[0],r[1]) for r in group])
    ratios = [(Fraction(r[5],r[6]),r[0],r[1]) for r in group if r[6]>0]
    if ratios:
        extrema(label+" cross/within", ratios)
print("Rows with D(P)/P_k^2 strictly decreasing across the five centers:",
      sum(all(a[7]*b[8]**2 > b[7]*a[8]**2 for a,b in zip(g,g[1:]))
          for n in rows if (g := [r for r in records if r[0]==n])))
```
