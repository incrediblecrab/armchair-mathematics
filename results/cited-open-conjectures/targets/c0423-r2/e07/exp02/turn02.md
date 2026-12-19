```python
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Each row is a distinct least-prime target from turn 1.
rows = [
    ("control", 1, 0, 22),
    ("7,13", 1, 7151, 300342),
    ("19", 1, 10631, 446502),
    ("31", 31, 117241, 152647782),
    ("37,43", 31, 122081, 158949462),
    ("53,59", 31, 1674601, 2180330502),
    ("61,67", 1891, 3601421, 286032058662),
    ("71,73,79,83", 1891, 6735581, 534953314182),
    ("89", 1891, 33247541, 2640586201302),
    ("97,101", 1891, 594975581, 47254150594182),
]

src = r"""
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I = long long;

I root(I n) {
    I r = sqrtl((long double)n);
    while ((r+1)*(r+1) <= n) ++r;
    while (r*r > n) --r;
    return r;
}
I mod(I a,I p) { a %= p; return a<0 ? a+p : a; }
I pw(I a,I e,I p) {
    I r=1;
    while(e) { if(e&1) r=r*a%p; a=a*a%p; e>>=1; }
    return r;
}
I inv(I a,I p) {
    I b=p,x=1,y=0;
    while(b) {
        I q=a/b;
        I r=a-q*b; a=b; b=r;
        r=x-q*y; x=y; y=r;
    }
    assert(a==1); return mod(x,p);
}
I sqrtprime(I a,I p) {
    a=mod(a,p);
    if(!a || p==2) return a;
    if(p%4==3) {
        I x=pw(a,(p+1)/4,p);
        return x*x%p==a ? x : -1;
    }
    if(pw(a,(p-1)/2,p)!=1) return -1;
    I d=p-1,j=0;
    while(!(d&1)) { d/=2; ++j; }
    I z=2;
    while(pw(z,(p-1)/2,p)==1) ++z;
    I c=pw(z,d,p), x=pw(a,(d+1)/2,p), y=pw(a,d,p);
    while(y!=1) {
        I i=0,v=y;
        while(v!=1) { v=v*v%p; ++i; }
        assert(i<j);
        I b=pw(c,1LL<<(j-i-1),p);
        x=x*b%p; c=b*b%p; y=y*c%p; j=i;
    }
    return x;
}

struct PR { int p,r; };
I t, A, h;
vector<PR> good;

// Enumerate (a,z mod a) with z² = -t mod a, in the unique
// nondecreasing ordering of the prime factors of a.
void forms(I a,I z,size_t start) {
    I v=2*z>a ? z-a : z;
    I d=t+v*v-a*a;
    if(d>0 || (d==0 && v>=0)) ++h;
    for(size_t j=start;j<good.size();++j) {
        I p=good[j].p,r=good[j].r;
        if(a*p>A) break;
        if(a%p==0) {
            assert(r!=0 && p!=2);
            I k=mod(-((z*z+t)/a),p)*inv(2*z%p,p)%p;
            forms(a*p,z+a*k,j);
        } else {
            I u=a==1 ? 1 : inv(a%p,p);
            I k=mod(r-z,p)*u%p;
            forms(a*p,z+a*k,r==0 ? j+1 : j);
            if(r!=0) {
                k=mod(-r-z,p)*u%p;
                forms(a*p,z+a*k,j);
            }
        }
    }
}

int main(int argc,char** argv) {
    t=atoll(argv[1]); A=root(4*t/3);
    int W=root(t)/5;
    vector<bool> composite(A+1);
    for(I i=2;i*i<=A;++i) if(!composite[i])
        for(I k=i*i;k<=A;k+=i) composite[k]=true;
    vector<I> rem(W+1);
    vector<int> mult(W+1,1);
    for(I w=0;w<=W;++w) rem[w]=t-25*w*w;
    for(I p=2;p<=A;++p) if(!composite[p]) {
        I r=sqrtprime(-t,p);
        if(r>=0) good.push_back({int(p),int(r)});
        if(p*p>t || p==5) continue;
        r=sqrtprime(t,p);
        if(r<0) continue;
        // Solve 5w = +/-r (mod p) and remove the entire p-part.
        while(r%5) r+=p;
        r/=5;
        auto sieve_root = [&](I w) {
            for(;w<=W;w+=p) {
                int e=0;
                do { rem[w]/=p; ++e; } while(rem[w]%p==0);
                if(p%4==3 && (e&1)) mult[w]=0;
                if(p%4==1) mult[w]*=e+1;
            }
        };
        sieve_root(r);
        if(r && p-r!=r) sieve_root(p-r);
    }
    I rf=0,first=-1;
    for(int w=0;w<=W;++w) {
        // Any remaining cofactor is 1 or a prime greater than sqrt(t).
        if(rem[w]%4==3) mult[w]=0;
        if(rem[w]>1 && rem[w]%4==1) mult[w]*=2;
        rf+=4LL*(w?2:1)*mult[w];
        if(first<0 && mult[w]) first=w;
    }
    h=0; forms(1,0,0);
    I u=-1,v=-1;
    if(first>=0) {
        I n=t-25*first*first;
        for(u=0;2*u*u<=n;++u) {
            v=root(n-u*u);
            if(u*u+v*v==n) break;
        }
        assert(u*u+v*v==n);
    }
    cout<<h<<" "<<rf<<" "<<first<<" "<<u<<" "<<v<<"\n";
}
"""

def python_count(t):
    from sympy import factorint, sqrt_mod
    h = 1
    for a in range(2, isqrt(4*t//3)+1):
        for z in sqrt_mod(-t, a, all_roots=True):
            z = int(z)
            z -= a * (2*z > a)
            d = t+z*z-a*a
            h += int(d > 0 or (d == 0 and z >= 0))
    rf, first, u, v = 0, -1, -1, -1
    for w in range(isqrt(t)//5+1):
        n = t-25*w*w
        fac = factorint(n)
        if any(p%4 == 3 and e%2 for p,e in fac.items()):
            continue
        rf += (2 if w else 1)*4*prod(e+1 for p,e in fac.items() if p%4 == 1)
        if first < 0:
            first = w
            for u in range(isqrt(n//2)+1):
                v = isqrt(n-u*u)
                if u*u+v*v == n:
                    break
            assert u*u+v*v == n
    return h,rf,first,u,v

def blockers(t):
    from sympy import primerange
    primes = list(primerange(2, isqrt(t)+1))
    for w in range(isqrt(t)//5+1):
        n = t-25*w*w
        for q in primes:
            if q*q > n:
                break
            e = 0
            while n%q == 0:
                n //= q
                e += 1
            if q%4 == 3 and e%2:
                yield w,q,e
                break
        else:
            q = None
        if q is None or q*q > n:
            # Only use the leftover if no blocker was already emitted.
            if q is not None and e%2 and q%4 == 3 and (t-25*w*w)%(q**e) == 0 and q*q <= (t-25*w*w) and n*q**e <= t-25*w*w and n%q != 0:
                continue
            assert n%4 == 3
            yield w,n,1

with TemporaryDirectory() as td:
    cc = shutil.which("g++") or shutil.which("clang++")
    exe = Path(td)/"counts"
    if cc:
        subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                       input=src, text=True, check=True)
    print("Y | t | h(-4t) | rf | b | signed R | R² | least w | P witness", flush=True)
    for Y,m,p,t in rows:
        assert not p or (t == 42*m*p and t%80 == 22)
        if cc:
            out = subprocess.check_output([str(exe), str(t)], text=True)
            h,rf,w,u,v = map(int,out.split())
        elif t <= 2_200_000_000:
            h,rf,w,u,v = python_count(t)
        else:
            print("compiler unavailable; deferred t =", t, flush=True)
            continue
        b = Fraction(5*rf-12*h,16)
        R = -4*b/(3*h)
        assert 1-R == Fraction(5*rf,12*h)
        if t in (22,300342,446502,152647782,158949462):
            assert (h,rf) == {22:(2,0),300342:(232,576),446502:(304,736),
                              152647782:(6240,15040),158949462:(5952,14688)}[t]
        xyz = None
        if w >= 0:
            assert u*u+v*v+25*w*w == t
            if u%2 == 0: u,v = v,u
            if u%5 != 1: u = -u
            if v%5 != 1: v = -v
            x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
            assert t == 20*(x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2)+2
            xyz = (x,y,z)
        elif t == 22:
            assert isqrt(t)//5 == 0 and t == 2*11
        else:
            # Independent trial division on the original, unmodified residuals.
            from sympy import primerange
            primes = list(primerange(3,isqrt(t)+1))
            for w0 in range(isqrt(t)//5+1):
                n = t-25*w0*w0
                for q in primes:
                    if q%4 != 3 or n%q: continue
                    v0,e = n,0
                    while v0%q == 0: v0//=q; e+=1
                    if e%2:
                        print("BLOCK",t,w0,q,e)
                        break
                else:
                    v0 = n
                    while v0%2 == 0: v0//=2
                    for q in primes:
                        if q*q > v0: break
                        while v0%q == 0: v0//=q
                    assert v0%4 == 3 and n%(v0*v0) != 0
                    print("BLOCK",t,w0,v0,1)
        print(Y,t,h,rf,b,R,R*R,w,xyz,sep=" | ",flush=True)
```
