```python
from math import gcd, isqrt
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sympy import integer_nthroot

# Search even for R >= 10^-12. Such a candidate must satisfy
# h^24 k^7 < C^4 q^8, since p > k^(1/4) q.
# The same CF list remains exhaustive: C < q^4 gives h < q and
# h sqrt(k) < q^(12/7). Since v/r^4 <= (p^2+h)/q^4
# <= sqrt(k)/q^2 + 2h/q^4, we have 4hv/r^4 < 4/q^(2/7)+8/q^2 < 1.
C = 10**12

source = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long I;
typedef unsigned __int128 W;
static I gcd_(I a,I b){while(b){I c=a%b;a=b;b=c;}return a;}
int main(void){
    I lo,hi,H,B;
    if(scanf("%llu%llu%llu%llu",&lo,&hi,&H,&B)!=4)return 1;
    I *L=calloc(H+1,sizeof(I));
    if(!L)return 2;
    for(I i=1;i<=H;i++)if(scanf("%llu",L+i)!=1)return 3;
    I K=L[1], splits=0, cf=0, emitted=0;
    for(I t=3;t*t<=hi;t+=2){ /* t=1 has only the exact positive convergent */
        I T=t*t*t*t, low=lo/t+1, high=hi/t;
        if(low<t)low=t;
        if(high>t*B)high=t*B;
        for(I r=low|1;r<=high;r+=2){
            if(gcd_(r,t)!=1)continue;
            W A=(W)r*r*r*r, z0=A/T;
            if(z0>K)break; /* first positive denominator already too large */
            I e=A%T, b=T, u=1, v=(I)z0, old_u=0, old_v=1;
            splits++;
            while(e){
                W prod=(W)u*v;
                if(prod>K)break; /* numerators and denominators are nondecreasing */
                cf++;
                I g=(e&1)?2:1, h=(e&1)?e:e/2;
                if(h<=H && prod<=L[h]/(g*g)){
                    printf("%llu %llu %llu %llu %llu %llu\n",r,t,u,v,g,h);
                    emitted++;
                }
                I z=b/e, next_e=b%e;
                if(!next_e)break;
                W next_v=(W)z*v+old_v;
                if(next_v>K)break;
                I next_u=(I)((W)z*u+old_u); /* u <= v */
                old_u=u; old_v=v; u=next_u; v=(I)next_v;
                b=e; e=next_e;
            }
        }
    }
    printf("counts %llu %llu %llu\n",splits,cf,emitted);
    free(L); return 0;
}
"""

def scan(exe, lo, hi):
    S = C**4 * hi**8
    H = int(integer_nthroot(C * hi**2, 6)[0])
    L = [int(integer_nthroot((S-1)//h**24, 7)[0]) for h in range(1, H+1)]
    B = int(integer_nthroot(L[0]+1, 4)[0])+1
    assert L[0] < 2**64 and hi**4 < 2**128 and hi**2 < 2**64
    data = f"{lo} {hi} {H} {B}\n" + " ".join(map(str,L))
    lines = run([exe], input=data, text=True, capture_output=True, check=True).stdout.splitlines()
    print("q in", (lo,hi), "open left; examined splits, CF terms, coarse hits:", lines[-1])
    assert len(lines)-1 == int(lines[-1].split()[-1])
    passes = win_bound = nontrivial = squares = wins = 0
    best_relaxed = best_nontrivial = closest = best_square = None
    for line in lines[:-1]:
        r,t,U,V,g,h = map(int,line.split())
        q, u, v = r*t, g*U, g*V
        X,Y,k = u*r**4, v*t**4, u*v
        assert abs(X-Y)==2*h and (X+Y)%2==0 and gcd(U,V)==1
        if k<2 or isqrt(k)**2==k or h**24*k**7 >= C**4*q**8:
            continue
        passes += 1
        W = Fraction(q**8, h**24*k**7)  # strict upper bound on R^4
        win_bound += W>1
        m = (X+Y)//2
        p0 = isqrt(m)
        p = min((p0,p0+1),key=lambda j:abs(j*j-m))
        row = (r,t,g,U,V,h,k,p,m-p*p)
        if best_relaxed is None or W>best_relaxed[0]:
            best_relaxed = W,row
        if isqrt(u)**2==u or isqrt(v)**2==v:
            # h < q < p: neither p^2-h nor p^2+h can be another square.
            continue
        nontrivial += 1
        if best_nontrivial is None or W>best_nontrivial[0]:
            best_nontrivial = W,row
        if closest is None or abs(m-p*p)<closest[0]:
            closest = abs(m-p*p),row
        if m!=p*p or gcd(p,k*q)!=1:
            continue
        squares += 1
        assert p**4-k*q**4==h*h
        R=Fraction(q**5,h**6*p**3*k)
        if best_square is None or R>best_square[0]:
            best_square = R,row
        if R>1:
            M,P=k*q**4,h*h*p*k*q
            y=pow(p,-1,q)
            x=(p*y-1)//q
            assert k*(q+y)**4>(p+x)**4 and M*M>P**3
            wins+=1
            print("WIN row,M,P,M^2,P^3:",row,M,P,M*M,P**3)
    print("exact size passes; W>1; both factors nonsquare; primitive square midpoints; wins:",
          passes,win_bound,nontrivial,squares,wins)
    print("row=(r,t,g,U,V,h,k,nearest_p,midpoint-p^2)")
    print("max W:",best_relaxed)
    print("max W with neither factor square:",best_nontrivial)
    print("closest such midpoint:",closest,"best exact R:",best_square,flush=True)

with TemporaryDirectory() as tmp:
    src,exe=Path(tmp)/"split.c",Path(tmp)/"split"
    src.write_text(source)
    run(["cc","-O3","-std=c11",str(src),"-o",str(exe)],check=True)
    for lo,hi in [(100_000,2_000_000),(2_000_000,10_000_000),(10_000_000,30_000_000)]:
        scan(str(exe),lo,hi)
```
