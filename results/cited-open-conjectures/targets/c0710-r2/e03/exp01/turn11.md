```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from collections import Counter, defaultdict
from math import gcd, isqrt
import shutil, subprocess

# Search the rational points of all 1,473 five-classes by a parameter
# independent of the step bound. For endpoint roots X,Y and an interior
# root Z at b in [0,h], write (Z-X)/(Y-X)=m/n in lowest terms.
# Solving h*(Z^2-X^2)=b*(Y^2-X^2) gives the formulas below up to scale.
D = 3200
src = r"""
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
using U=uint64_t;
using M=uint32_t;
template<int p> struct Sieve {
    M mask[p][p]{};
    Sieve() {
        bool sq[p]{};
        for(int x=0;x<p;++x) sq[x*x%p]=true;
        for(int a=0;a<p;++a)for(int q=0;q<p;++q)
            for(int j=0;j<=18;++j) if(sq[(a+j*q)%p]) mask[a][q]|=M(1)<<j;
    }
    M get(U a,U q)const{return mask[a%p][q%p];}
};
Sieve<64> s64; Sieve<63> s63; Sieve<65> s65;
Sieve<11> s11; Sieve<17> s17; Sieve<19> s19;
bool square(U v){
    U r=U(std::sqrt(double(v)));
    while(r*r>v)--r;
    while((r+1)*(r+1)<=v)++r;
    return r*r==v;
}
int main(int argc,char**argv){
    int bound=std::atoi(argv[1]);
    U tested=0;
    for(int h=4;h<=18;++h)for(int b=1;b<h;++b)
      for(int n=2;n<=bound;++n)
        for(int m=b*n/h+1;h*U(m)*m<=b*U(n)*n;++m){
            if(std::gcd(m,n)!=1)continue;
            ++tested;
            U x=b*U(n)*n-h*U(m)*m;
            U a=x*x,q=4*U(m)*n*(n-m)*(h*m-b*n);
            M v=((M(1)<<(h+1))-1)&s64.get(a,q)&s63.get(a,q)&s65.get(a,q);
            if(__builtin_popcount(v)<5)continue;
            v&=s11.get(a,q)&s17.get(a,q)&s19.get(a,q);
            if(__builtin_popcount(v)<5)continue;
            M exact=0;
            while(v){
                int j=__builtin_ctz(v);
                if(square(a+j*q))exact|=M(1)<<j;
                v&=v-1;
            }
            if(__builtin_popcount(exact)>=5)
                std::printf("%d %d %d %d %u\n",h,b,m,n,exact);
        }
    std::printf("tested %llu\n",(unsigned long long)tested);
}
"""
with TemporaryDirectory() as td:
    source, exe = Path(td)/"points.cpp", Path(td)/"points"
    source.write_text(src)
    subprocess.run([shutil.which("c++"), "-std=c++17", "-O3", "-march=native",
                    str(source), "-o", str(exe)], check=True)
    lines = subprocess.check_output([str(exe), str(D)], timeout=220).splitlines()

def square(v):
    return v >= 0 and isqrt(v)**2 == v

def reflect(t):
    return tuple(t[-1]-j for j in reversed(t))

print("Reduced conic parameters tested with denominator <=", D, ":", lines[-1].decode())
points = defaultdict(set)
for row in lines[:-1]:
    h,b,m,n,mask = map(int,row.split())
    x = b*n*n-h*m*m
    a,q = x*x,4*m*n*(n-m)*(h*m-b*n)
    hits = [j for j in range(h+1) if square(a+j*q)]
    assert sum(1<<j for j in hits)==mask and {0,b,h}<=set(hits)
    for c in combinations(hits[1:-1],3):
        t = (0,*c,h)
        if gcd(*t)!=1:
            continue
        g = gcd(*(isqrt(a+j*q) for j in t))
        A,Q = a//(g*g),q//(g*g)
        assert (A*g*g,Q*g*g)==(a,q) and gcd(A,Q)==1
        p = min(t,reflect(t))
        if p==t:
            points[p].add((A,Q))
        if p==reflect(t):
            points[p].add((A+h*Q,-Q))

print("Classes with points:",len(points),"oriented directions:",sum(map(len,points.values())))
print("Directions per nonempty class:",sorted(Counter(map(len,points.values())).items()))
print("Directions with normalized |step| > 10,000:",
      sorted((p,A,Q) for p,L in points.items() for A,Q in L if abs(Q)>10000))
print("Largest normalized |step|:",max(abs(Q) for L in points.values() for A,Q in L))

hist, zero_class = Counter(), Counter()
cert = None
for p,L in sorted(points.items()):
    for a,q in L:
        for d in range(1,56//p[-1]+1):
            for b in range(57-d*p[-1]):
                A,Q = d*d*a-b*d*q,d*q
                hits = [(j,isqrt(A+j*Q)) for j in range(57) if square(A+j*Q)]
                assert all(square(A+(b+d*k)*Q) for k in p)
                hist[len(hits)] += 1
                if (p,a,q)==((0,1,4,9,16),0,1):
                    zero_class[len(hits)] += 1
                if cert is None or len(hits)>len(cert[-1]):
                    cert = (p,a,q,b,d,A,Q,hits)
print("All embeddings, one orientation up to reversal:",sorted(hist.items()))
print("Maximum certificate (p,a,q,b,d,A,Q,index/root pairs):",cert)
print("Independently complete nonempty class, placement histogram:",sorted(zero_class.items()))
```
