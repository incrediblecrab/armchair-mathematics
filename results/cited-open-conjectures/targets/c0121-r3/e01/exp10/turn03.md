```python
from math import comb
from fractions import Fraction
from random import Random

# Strip off bin(a,d1)bin(c,d4), then test the infimum of the full
# curvature ratio over all a,c that keep the two neighboring terms positive.
rng = Random(610038)
def bounds(b,U,W,L,R):
    if min(L,R) < -b:
        return 1,0
    return max(-U,-W,-U-L,-W-R,-b-L-R), b

def row(n,k,m,lo,hi):
    # C(n,k-i) C(m+i,i) for consecutive feasible i, by exact recurrence.
    v = comb(n,k-lo)*comb(m+lo,lo)
    out = [v]
    for i in range(lo,hi):
        v = (v*(k-i)*(m+i+1))//((n-k+i+1)*(i+1))
        out.append(v)
    return out

def raw(b,U,W,L,R,t):
    il,jl = max(0,-t-L),max(0,-t-R)
    ih,jh = min(U,b-t-jl),min(W,b-t-il)
    if min(t+U,t+W)<0 or ih<il or jh<jl or t+ih+jh<0:
        return 0
    A = row(t+U+L,U,t+W,il,ih)
    D = row(t+W+R,W,t+U,jl,jh)
    kl,kh = max(0,t+il+jl),min(b,t+ih+jh)
    K = [comb(b,kl)]
    for k in range(kl,kh):
        K.append(K[-1]*(b-k)//(k+1))
    ans = 0
    for i,ai in enumerate(A,il):
        j0,j1 = max(jl,-t-i),min(jh,b-t-i)
        ans += ai*sum(d*k for d,k in zip(D[j0-jl:j1-jl+1],
                                        K[t+i+j0-kl:t+i+j1-kl+1])) if j1>=j0 else 0
    return ans

def offset(b,u,w):
    return rng.choice([-b,-b+rng.randrange(b+1),-b//2,-1,0,1,w-1,w,w+1,
                       u+w,rng.randrange(2*(b+u+w)+1),1024,10**5])
def run():
    tested = [0]*4
    rawfails = [0]*4
    best = [None]*4
    for rep in range(2400):
        b,U,W = (rng.choice([0,1,3,7,12,24,48,96,192,384]) for _ in range(3))
        L,R = offset(b,U,W),offset(b,W,U)
        lo,hi = bounds(b,U,W,L,R)
        if hi-lo<2:
            continue
        case = int(L>W)+2*int(R>U)
        cache = {}
        # Sample support edges, the mode region, and allocation changes near
        # t=0,-L,-R, where different binomial cutoffs become active.
        centers = {lo+1,hi-1,(lo+hi)//2,rng.randrange(lo+1,hi),
                   *(p+k for p in (0,-L,-R) for k in (-1,0,1))}
        for t in sorted(centers):
            if not lo<t<hi:
                continue
            for z in (t-1,t,t+1):
                if z not in cache:
                    cache[z] = raw(b,U,W,L,R,z)
            l,m,r = (cache[z] for z in (t-1,t,t+1))
            assert min(l,m,r)>0, (b,U,W,L,R,t)
            x,y = t+U+L,t+W+R
            n,d = m*m*(x+1)*(y+1),l*r*x*y
            tested[case] += 1
            rawfails[case] += m*m<l*r
            if n<d:
                s = 1
                while n*(s+1)**2 >= d*s*s:
                    s *= 2
                a,c = x+s,y+s
                alpha = (-a+U,L-W,-b-L-R,-c+W,R-U)
                triple = tuple(v*comb(a,x+j)*comb(c,y+j)
                               for v,j in zip((l,m,r),(-1,0,1)))
                print("HIT: (a,b,c), fixed exponents, x6 center, coefficients:",
                      (a,b,c),alpha,t+U,triple)
                return
            if best[case] is None or n*best[case][1]<d*best[case][0]:
                best[case] = n,d,(b,U,W,L,R,t)
    for case,(n,d,witness) in enumerate(best):
        # Rigorous short rational enclosure rather than printing giant integers.
        k = 10**8*n//d
        print("L>W:",bool(case&1),"R>U:",bool(case&2),
              "triples:",tested[case],"raw failures:",rawfails[case],
              "floor(10^8 * min limiting ratio):",k,"at (b,U,W,L,R,t):",witness)
    print("No full-coefficient failure in the sampled triples, for any admissible a,c.")
run()
```
