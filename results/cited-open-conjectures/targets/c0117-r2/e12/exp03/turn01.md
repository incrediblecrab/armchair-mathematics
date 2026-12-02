```python
from math import comb, factorial
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil
import numpy as np
from sympy import prevprime

grid = [(u, u + delta) for u in (256, 320, 384) for delta in (1, 33, 97)]
sizes = sorted({8} | {s for u, v in grid for s in (u, u+1, v, v+1)})
N, K = max(sizes), 189
primes, modulus, q = [], 1, 1 << 26
while modulus <= factorial(N):
    q = int(prevprime(q))
    primes.append(q)
    modulus *= q

# Compute Gessel's series modulo each prime. One Toda step costs one
# coefficient of precision; start F_1 at degree N+K-1.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using i64 = int64_t;
int main() {
    int N,K,R,H;
    if(scanf("%d%d%d%d",&N,&K,&R,&H)!=4) return 1;
    vector<int> sizes(R), primes(H);
    for(auto &s:sizes) scanf("%d",&s);
    for(auto &p:primes) scanf("%d",&p);
    const int T=N+K-1;
    for(int p:primes) {
        vector<int> fac(T+1,1),inv(T+1,1),f(T+1),prev(T+1),next(T+1);
        vector<int> b(T+1),e(T+1),er(T+1),pr(T+1);
        for(int i=1;i<=T;++i) fac[i]=(i64)fac[i-1]*i%p;
        i64 x=fac[T], y=1;
        for(int a=p-2;a;a>>=1,x=x*x%p) if(a&1) y=y*x%p;
        inv[T]=y;
        for(int i=T;i>0;--i) inv[i-1]=(i64)inv[i]*i%p;
        for(int i=0;i<=T;++i) f[i]=(i64)inv[i]*inv[i]%p;
        prev[0]=1;
        for(int k=1,M=T;k<=K;++k,--M) {
            for(int s:sizes) {
                uint32_t z=(i64)f[s]*fac[s]%p*fac[s]%p;
                fwrite(&z,sizeof(z),1,stdout);
            }
            if(k==K) break;
            for(int i=0;i<M;++i) {
                e[i]=(i64)(i+1)*f[i+1]%p;
                er[M-1-i]=e[i];
                b[M-1-i]=(i64)(i+1)*e[i]%p;
            }
            for(int i=1;i<=M;++i) pr[M-i]=prev[i];
            for(int t=0;t<M;++t) {
                i64 acc=(i64)f[t]*b[M-1];
                for(int r=0;r<t;++r) {
                    acc+=(i64)f[r]*b[M-1-t+r]
                        -(i64)e[r]*er[M-t+r]-(i64)next[r]*pr[M-t+r];
                }
                int z=acc%p;
                next[t]=z<0?z+p:z;
            }
            prev.swap(f); f.swap(next);
        }
    }
}
'''
# Each signed dot product stays inside int64, before the modular reduction.
assert 2*(N+K)*(max(primes)-1)**2 < 2**63
with TemporaryDirectory() as td:
    source, exe = Path(td)/"gessel.cpp", Path(td)/"gessel"
    source.write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc, "No C++ compiler for modular dot products"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++11", str(source),
                    "-o", str(exe)], check=True)
    data = " ".join(map(str, [N,K,len(sizes),len(primes),*sizes,*primes]))
    out = subprocess.run([str(exe)], input=data.encode(), stdout=subprocess.PIPE,
                         check=True).stdout

res = np.frombuffer(out, dtype=np.uint32).reshape(len(primes), K*len(sizes))
values = [0]*(K*len(sizes))
M = 1
for q, row in zip(primes, res):
    inv = pow(M, -1, q)
    values = [a + M*(((int(b)-a%q)*inv)%q) for a,b in zip(values,row)]
    M *= q
U = {s: [0]+values[t::len(sizes)] for t,s in enumerate(sizes)}
p = {s: [0]+[b-a for a,b in zip(U[s],U[s][1:])] for s in sizes}
for s in sizes:
    assert U[s][2] == comb(2*s,s)//(s+1)
    assert all(x >= 0 for x in p[s]) and U[s][-1] <= factorial(s)
assert p[8][1:9] == [1,1429,14337,17557,6105,841,49,1]
print("CRT primes, reconstruction modulus bits, largest factorial bits:",
      len(primes), M.bit_length(), factorial(N).bit_length())

# h_s(k)=t_s(k)/p(s,k) is the insertion ratio, NOT p(s+1,k)/p(s,k).
bases = {s for uv in grid for s in uv}
t = {s: [0]+[p[s+1][k]-p[s][k-1] for k in range(1,K+1)] for s in bases}
A = {s: {j: min(factorial(s)-U[s][96], comb(s,j)**2*factorial(s-j))
         for j in range(97,K+1)} for s in bases}
for s in bases:
    for j in range(97,K+1):
        assert p[s][j] <= A[s][j]
        assert j*p[s][j] <= t[s][j] <= (2*s-1)*p[s][j]

rows = []
for u,v in grid:
    group = []
    for d in range(156,191):
        C = sum(p[u][i]*t[v][d-i]-t[u][i]*p[v][d-i]
                for i in range(d-96,97))
        L = 0
        for j in range(97,d):
            i = d-j
            L += A[v][j]*max(0,t[u][i]-j*p[u][i])
            L += A[u][j]*max(0,(2*u-1)*p[v][i]-t[v][i])
        B = sum(p[u+1][i]*p[v][d-i] for i in range(1,d))
        D = sum(p[u][i]*p[v+1][d-i] for i in range(1,d))-B
        F = D-C
        assert F >= -L
        group.append((u,v,d,C,L,F,D,B))
        if D < 0:
            print("COUNTEREXAMPLE m,n,d,D:", u+1,v,d,D)
    rows.extend(group)
    safe = [d for _,_,d,C,L,*_ in group if C >= L]
    print("u,v",u,v,"core>=loss degrees",safe,
          "actual fringe signs (-,0,+)",[sum((F>0)-(F<0)==a for *_,F,D,B in group)
                                           for a in (-1,0,1)])

print("triples, core>0, core>=loss, full coefficient>0:",
      len(rows),sum(r[3]>0 for r in rows),sum(r[3]>=r[4] for r in rows),
      sum(r[6]>0 for r in rows))
for label,key,fn in [
    ("min D/B",lambda r: Fraction(r[6],r[7]),min),
    ("min actual fringe/core",lambda r: Fraction(r[5],r[3]),min),
    ("max actual fringe/core",lambda r: Fraction(r[5],r[3]),max),
    ("max loss bound/core",lambda r: Fraction(r[4],r[3]),max)]:
    r = fn(rows,key=key)
    z = key(r)
    print(label,"at (u,v,d)",r[:3],"floor(10^12 * ratio)",
          10**12*z.numerator//z.denominator)
```
