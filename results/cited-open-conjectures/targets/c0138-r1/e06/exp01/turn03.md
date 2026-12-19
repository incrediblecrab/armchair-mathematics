```python
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import integer_nthroot

# Extend the same exhaustive R >= 10^-12 search. Print each completed
# interval separately so that the certified endpoint is unambiguous.
C = 10**12
src = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long I;
typedef unsigned __int128 W;
static I gcd_(I a,I b){while(b){I c=a%b;a=b;b=c;}return a;}
int main(void){
    I lo,hi,H,B;
    if(scanf("%llu%llu%llu%llu",&lo,&hi,&H,&B)!=4)return 1;
    I *L=calloc(H+1,sizeof(*L));
    if(!L)return 2;
    for(I i=1;i<=H;i++)if(scanf("%llu",&L[i])!=1)return 3;
    I K=L[1],splits=0,terms=0,hits=0;
    for(I t=3;t*t<=hi;t+=2){
        I T=t*t*t*t,low=lo/t+1,high=hi/t;
        if(low<t)low=t;
        if(high>t*B)high=t*B;
        for(I r=low|1;r<=high;r+=2){
            if(gcd_(r,t)!=1)continue;
            W A=(W)r*r*r*r, z0=A/T;
            if(z0>K)break;
            I e=A%T,b=T,u=1,v=(I)z0,pu=0,pv=1;
            splits++;
            while(e){
                W prod=(W)u*v;
                if(prod>K)break;
                terms++;
                I odd=e&1,h=odd?e:e/2;
                if(h<=H && prod<=(L[h]>>(2*odd))){
                    printf("%llu %llu %llu %llu %llu %llu\n",r,t,u,v,1+odd,h);
                    hits++;
                }
                I z=b/e,ne=b%e;
                if(!ne)break;
                W nv=(W)z*v+pv;
                if(nv>K)break;
                I nu=(I)((W)z*u+pu);
                pu=u;pv=v;u=nu;v=(I)nv;b=e;e=ne;
            }
        }
    }
    printf("END %llu %llu %llu\n",splits,terms,hits);
    free(L);return 0;
}
"""

def scan(exe, lo, hi):
    S = C**4 * hi**8 - 1
    H = int(integer_nthroot(C*hi**2, 6)[0])
    L = [int(integer_nthroot(S//h**24, 7)[0]) for h in range(1, H+1)]
    B = int(integer_nthroot(L[0]+1, 4)[0])+1
    assert hi**2 < 2**64 and hi**4 < 2**128 and L[0] < 2**64
    data = f"{lo} {hi} {H} {B}\n" + " ".join(map(str, L))
    lines = run([exe], input=data, text=True, capture_output=True, check=True).stdout.splitlines()
    label, splits, terms, nhits = lines.pop().split()
    assert label == "END" and int(nhits) == len(lines)
    passes = above_one = nonsq_factors = squares = wins = 0
    best = closest = best_R = None
    for line in lines:
        r,t,U,V,g,h = map(int,line.split())
        q,u,v = r*t,g*U,g*V
        X,Y,k = u*r**4,v*t**4,u*v
        assert lo < q <= hi and gcd(r,t) == gcd(U,V) == 1
        assert abs(X-Y) == 2*h and (X+Y)%2 == 0
        if k<2 or isqrt(k)**2==k or h**24*k**7 >= C**4*q**8:
            continue
        passes += 1
        W = Fraction(q**8,h**24*k**7)
        above_one += W>1
        m = (X+Y)//2
        p = isqrt(m)
        if (p+1)**2-m < m-p*p:
            p += 1
        row = (r,t,g,U,V,q,k,h,p,m-p*p)
        if best is None or W > best[0]:
            best = W,row
        if isqrt(u)**2!=u and isqrt(v)**2!=v:
            nonsq_factors += 1
            if closest is None or abs(m-p*p)<closest[0]:
                closest = abs(m-p*p),row
        if m != p*p or gcd(p,k*q)!=1:
            continue
        squares += 1
        M,P=k*q**4,h*h*p*k*q
        R=Fraction(M*M,P**3)
        assert p**4-M == h*h and R == Fraction(q**5,h**6*p**3*k) and R**4<W
        y=pow(p,-1,q)
        x=(p*y-1)//q
        convergent=k*(q+y)**4>(p+x)**4
        if best_R is None or R>best_R[0]:
            best_R=R,row,convergent
        if R>1:
            assert convergent
            wins+=1
            print("WIN row,M,P,M²,P³:",row,M,P,M*M,P**3,flush=True)
    print(f"({lo},{hi}]: splits={splits} CF={terms} coarse={nhits} "
          f"exact={passes} W>1={above_one} both_nonsquare={nonsq_factors} "
          f"primitive_midpoints={squares} wins={wins}",flush=True)
    print("max W row (W=q^8/(h^24*k^7)):",best and best[1],
          "closest both-nonsquare:",closest,"best R:",best_R,flush=True)

print("row = (r,t,g,U,V,q,k,h,nearest_p,midpoint-p²)",flush=True)
started=monotonic()
with TemporaryDirectory() as tmp:
    path,exe=Path(tmp)/"s.c",Path(tmp)/"s"
    path.write_text(src)
    run(["cc","-O3","-std=c11",str(path),"-o",str(exe)],check=True)
    lo=30_000_000
    rate=None
    for hi in (100_000_000,200_000_000,350_000_000,500_000_000,750_000_000,1_000_000_000):
        if rate is not None and monotonic()-started+1.6*rate*(hi-lo)>275:
            break
        tick=monotonic()
        scan(str(exe),lo,hi)
        rate=(monotonic()-tick)/(hi-lo)
        lo=hi
    print("completed odd-denominator endpoint:",lo,flush=True)
```
