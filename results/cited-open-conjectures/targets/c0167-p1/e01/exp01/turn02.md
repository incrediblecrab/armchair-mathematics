```python
from itertools import combinations, product
from functools import lru_cache
from math import isqrt, sqrt, floor
from collections import Counter

D = 1 << 96
Q = 2*D
counts, proxy = Counter(), Counter()
best, proxy_fail = {}, {}

@lru_cache(maxsize=65536)
def radical_floor(m, t):
    return isqrt((D*m)**2 // t)

def minors(w, h):
    p = [1, h-Q*w[0]]
    for a,b in zip(w,w[1:]):
        p.append((h-Q*b)*p[-1] - Q*Q*a*b*p[-2])
    return p

def above(w,h):
    p = minors(w,h)
    return sum((u < 0) != (v < 0) for u,v in zip(p,p[1:]))

def test(w, label):
    a,b,c,d,e,f = w
    k,l = a+b,e+f
    deg = (k-1,k+c-1,b+c+d-1,c+d+e-1,l+d-1,l-1)
    I = sum(D*v*(v-1)//(2*t) for v,t in zip(w,deg))
    cross = tuple(zip(w,w[1:],deg,deg[1:]))
    S = I + sum(radical_floor(i*j,t*u) for i,j,t,u in cross)
    L,H = 2*S-1,2*(S+11)+1
    counts[label] += 1
    if k==l:
        # Test a rational sufficient condition for the entire balanced family.
        # The second quotient eigenvalue exceeds k by strict interlacing on
        # each end of the Jacobi matrix (P2(k)=0); its sign cut is central.
        # Each half's Perron root is at most its Frobenius norm, hence at most
        # k+c-ac/(k+c) on the left, or k+d-fd/(k+d) on the right.
        # The harmonic index sum 2/(du+dv) is a lower bound for R.
        hl = I + sum(2*D*i*j//(t+u) for i,j,t,u in cross)
        num,den = c*(b+c),k+c
        if d*(e+d)*den < num*(k+d):
            num,den = d*(e+d),k+d
        delta = (hl-D*k)*den-D*num
        s = "positive" if delta>0 else "negative" if delta+11*den<0 else "undecided"
        proxy[s] += 1
        if s!="positive" and s not in proxy_fail:
            proxy_fail[s] = (w,delta,den*D)
    if H < Q*min(k,l):
        print("COUNTEREXAMPLE by clique interlacing", w,deg,(L,H),Q)
        raise SystemExit
    bound = best[label][0] if label in best else Q*sum(w)
    h = (L-bound-1)//2*2+1
    if above(w,h)<=1:
        return
    if above(w,L)>=2:
        print("COUNTEREXAMPLE" if above(w,H)>=2 else "UNRESOLVED",
              w,deg,"R bounds", (L,H), "/",Q,"upper-end minors",minors(w,H))
        raise SystemExit
    lo,hi = Q*min(k,l)-1,L
    while hi-lo>2:
        z = lo+2*((hi-lo)//4)
        if above(w,z)>=2:
            lo=z
        else:
            hi=z
    if H-lo<bound:
        best[label]=(H-lo,L-hi,w,(L,H),(lo,hi))

# Exhaust all six-clique paths on at most 31 vertices, modulo reversal.
for cuts in combinations(range(1,32),6):
    w=tuple(y-x for x,y in zip((0,)+cuts,cuts))
    if w<=w[::-1]:
        test(w,"small balanced" if sum(w[:2])==sum(w[-2:]) else "small unequal")

# Tune unequal end totals so the two disconnected three-clique halves
# have almost equal Perron roots. Floating point only proposes integers.
# The half polynomial is x^3-(a+b+c)x^2+ac*x+abc.
def left_perron(a,b,c):
    lo,hi=max(a+b,b+c),a+b+c
    for _ in range(53):
        x=(lo+hi)/2
        if x*x*(x-(a+b+c))+a*c*(x+b)>0:
            hi=x
        else:
            lo=x
    return (lo+hi)/2

for k in (32,128,2048,10**5,10**8,10**12):
    seeds={1,2,3,isqrt(isqrt(k)),round(k**(1/3)),isqrt(k),k//8,k//3,k//2}
    splits=sorted({v for z in seeds for v in (z,k-z) if 0<v<k})
    mid=sorted({1,2,3,7,isqrt(isqrt(k)),round(k**(1/3)),isqrt(k),k//10,k//2,k,3*k})
    for b,c in product(splits,mid):
        a=k-b
        x=left_perron(a,b,c)
        for d in mid:
            batch=set()
            for u in splits:
                batch.add((u,k-u))
                # Fix e=u and solve for f, or fix f=u and solve for e.
                den=x*x-d*(x+u)
                if den>0 and x>u+d:
                    f0=floor(x*x*(x-u-d)/den)
                    batch.update((u,v) for v in range(max(1,f0-1),f0+3))
                den=x*x-u*d
                if den>0 and x>max(u,d):
                    e0=floor(x*(x-u)*(x-d)/den)
                    batch.update((v,u) for v in range(max(1,e0-1),e0+3))
            for e,f in batch:
                w=(a,b,c,d,e,f)
                if e+f==k:
                    if w<=w[::-1]:
                        test(w,"large balanced")
                elif b!=e and c!=d:
                    test(w,"tuned unequal k="+str(k))
    print("finished k",k,flush=True)

print("Harmonic vs half-root proxy on balanced cases:",dict(proxy),proxy_fail)
for label in counts:
    up,low,w,rb,eb=best[label]
    print(label, "certified positives",counts[label],"close tuple",w,
          "gap in",(low,up),"/",Q,"approx",up/Q)
```
