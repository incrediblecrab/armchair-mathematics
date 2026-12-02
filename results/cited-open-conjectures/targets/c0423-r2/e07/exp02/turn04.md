```python
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from sympy import isprime, primerange

src = r"""
#include <cassert>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;
using I = long long;

I root(I n) {
    I r=sqrtl((long double)n);
    while ((r+1)*(r+1)<=n) ++r;
    while (r*r>n) --r;
    return r;
}
I mod(I n,I p) { I a=n%p; return a<0?a+p:a; }
I power(I a,I e,I p) {
    I v=1;
    for (;e;e/=2,a=a*a%p) if(e&1) v=v*a%p;
    return v;
}
I inverse(I a,I p) {
    I b=p,x=1,y=0;
    while(b) {
        I q=a/b;
        I r=a-q*b; a=b; b=r;
        r=x-q*y; x=y; y=r;
    }
    assert(a==1);
    return mod(x,p);
}
I sqrtp(I a,I p) {
    a=mod(a,p);
    if(p==2 || !a) return a;
    if(p%4==3) {
        I x=power(a,(p+1)/4,p);
        return x*x%p==a ? x : -1;
    }
    if(power(a,(p-1)/2,p)!=1) return -1;
    I d=p-1,j=0;
    while(!(d&1)) { d/=2; ++j; }
    I n=2; while(power(n,(p-1)/2,p)==1) ++n;
    I c=power(n,d,p), x=power(a,(d+1)/2,p), y=power(a,d,p);
    while(y!=1) {
        I i=0,v=y;
        while(v!=1) { v=v*v%p; ++i; }
        assert(i<j);
        I b=power(c,1LL<<(j-i-1),p);
        x=x*b%p; c=b*b%p; y=y*c%p; j=i;
    }
    return x;
}

struct PR { int p,r; };
vector<PR> good;
I t,A,h;

// Each CRT or Hensel extension visits one root of z²=-t mod a.
// Sorting the factors of a makes the enumeration duplicate-free.
void forms(I a,I z,size_t start) {
    I v=2*z>a ? z-a : z;
    I diff=t+v*v-a*a;
    if(diff>0 || (diff==0 && v>=0)) ++h;
    for(size_t j=start;j<good.size();++j) {
        I p=good[j].p,r=good[j].r;
        if(a*p>A) break;
        if(a%p==0) {
            assert(r && p!=2);
            I k=mod(-((z*z+t)/a),p)*inverse(2*z%p,p)%p;
            forms(a*p,z+a*k,j);
        } else {
            I u=a==1?1:inverse(a%p,p);
            I k=mod(r-z,p)*u%p;
            forms(a*p,z+a*k,r==0 ? j+1 : j);
            if(r) forms(a*p,z+a*(mod(-r-z,p)*u%p),j);
        }
    }
}

int main() {
    while(cin>>t) {
        A=root(4*t/3);
        const int W=root(t)/5;
        vector<bool> composite(A+1);
        for(I p=2;p*p<=A;++p) if(!composite[p])
            for(I j=p*p;j<=A;j+=p) composite[j]=true;
        good.clear();
        vector<I> rem(W+1);
        vector<int> mult(W+1,1);
        for(I w=0;w<=W;++w) rem[w]=t-25*w*w;
        for(I p=2;p<=A;++p) if(!composite[p]) {
            I r=sqrtp(-t,p);
            if(r>=0) good.push_back({int(p),int(r)});
            if(p*p>t || p==5) continue;
            r=sqrtp(t,p);
            if(r<0) continue;
            while(r%5) r+=p;
            r/=5;
            auto sieve = [&](I w) {
                for(;w<=W;w+=p) {
                    int e=0;
                    assert(rem[w]%p==0);
                    do { rem[w]/=p; ++e; } while(rem[w]%p==0);
                    if(p%4==3 && (e&1)) mult[w]=0;
                    if(p%4==1) mult[w]*=e+1;
                }
            };
            sieve(r);
            if(r && p-r!=r) sieve(p-r);
        }
        I rf=0,first=-1,positive=0;
        for(int w=0;w<=W;++w) {
            if(rem[w]%4==3) mult[w]=0;
            if(rem[w]>1 && rem[w]%4==1) mult[w]*=2;
            if(mult[w]) {
                if(first<0) first=w;
                ++positive;
            }
            rf+=4LL*(w?2:1)*mult[w];
        }
        h=0;
        forms(1,0,0);
        cout<<t<<" "<<h<<" "<<rf<<" "<<W<<" "<<positive<<" "<<first<<endl;
    }
}
"""

targets = [
    (22, (2, 0), None),
    (152647782, (6240, 15040), (1167, -403, -408)),
    (265695857086422, None, (799861, -1420274, -1420276)),
    (330778720110342, None, (-932418, 1561533, 1561532)),
]
with TemporaryDirectory() as d:
    import shutil
    exe = str(Path(d)/"counts")
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    lines = subprocess.check_output([exe], input="".join(f"{t}\n" for t,_,_ in targets),
                                    text=True).splitlines()
assert len(lines) == len(targets)
for line,(t,known,xyz) in zip(lines,targets):
    T,h,rf,W,positive,w = map(int,line.split())
    assert T==t and W==isqrt(t)//5
    assert known is None or known==(h,rf)
    b = Fraction(5*rf-12*h,16)
    R = -4*b/(3*h)
    if xyz is not None:
        x,y,z = xyz
        assert t==20*(x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2)+2
        assert w==abs(y-z)
    else:
        assert R==1 and b<0 and W==0 and t==2*11
    print("t,h,rf,b,R,R²,positive residuals/total,least w:",
          t,h,rf,b,R,R*R,f"{positive}/{W+1}",w)

forced = {11,17,23,29,41,47,191}
for Y,p in [(109,3345368501),(127,4164824861)]:
    t = 42*31*61*p
    assert isprime(p) and t%80==22
    fixed = free = Fraction(1)
    for q in sorted(forced | set(primerange(11,Y+1))):
        def chi(n):
            return 0 if n%q==0 else (1 if pow(n%q,(q-1)//2,q)==1 else -1)
        a = -sum(chi(4*x**3+5*x*x-10*x+5) for x in range(q))
        F = {s: Fraction((q-s)**2,q*(q-a*s+s*s)) for s in (-1,0,1)}
        s = chi(-t)
        if q in forced:
            assert s==-1
            fixed *= F[s]
        else:
            assert F[s]>max(F[u] for u in F if u!=s)
            free *= F[s]
    print("Y, optimized free product, product including seven fixed factors:",Y,free,fixed*free)
```
