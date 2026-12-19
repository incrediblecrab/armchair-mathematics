```python
from collections import Counter, defaultdict
from bisect import bisect_right
from functools import lru_cache, reduce
from fractions import Fraction as F
from math import gcd, isqrt, log, prod
import numpy as np
import sympy as s

x = s.Symbol("x")

def outside_three_fifths(c):
    # Reverse 5^6 f(3x/5), then apply the strict Schur test.
    a = [v * 3**(6-i) * 5**i for i,v in enumerate(c)][::-1]
    while len(a) > 1:
        u,v = a[0],a[-1]
        if abs(u) <= abs(v):
            return False
        a = [u*a[i]-v*a[-1-i] for i in range(len(a)-1)]
        g = reduce(gcd,a)
        a = [z//g for z in a]
    return True

def radial_intervals(c):
    D = 1 << 35
    centers = [(round(z.real*D),round(z.imag*D)) for z in np.roots(c)]
    ans = []
    for u,v in centers:
        # Exact Gaussian-integer Taylor coefficients of D^6 f((u+iv+w)/D).
        a = [(1,0)]
        for i,k in enumerate(c[1:],1):
            b = [(h*u-j*v,h*v+j*u) for h,j in a] + [(0,0)]
            b[0] = (b[0][0]+k*D**i,b[0][1])
            for l,(h,j) in enumerate(a,1):
                b[l] = (b[l][0]+h,b[l][1]+j)
            a = b
        for H in (4,16,64,256,1024,4096):
            if H*max(map(abs,a[1])) > sum((abs(h)+abs(j))*H**i
                                            for i,(h,j) in enumerate(a) if i!=1):
                break
        else:
            raise ArithmeticError(("uncertified disk",c,u,v))
        L = isqrt(u*u+v*v)
        ans.append((F(L-H,D),F(L+1+H,D),H))
    for i,(u,v) in enumerate(centers):
        for j,(w,z) in enumerate(centers[:i]):
            assert (u-w)**2+(v-z)**2 > (ans[i][2]+ans[j][2])**2
    return [(l,h) for l,h,_ in ans]

def cutoffs(c):
    M,E = F(1),F(1)
    for l,h in radial_intervals(c):
        assert h < 1 or l > 1, (c,l,h)
        M *= max(1,l)
        t = h if h < 1 else 1/l
        E /= 1-t
    # M is a lower bound, E an upper bound for exp(B).
    # All comparisons determining the outward cutoffs are rational.
    def bound(k):
        a = max(0,int(k*log(float(E))/log(float(M))))
        target = E**k
        while M**(a+1) <= target:
            a += 1
        while M**a > target:
            a -= 1
        return a
    return bound(2),bound(8)

counts = Counter()
survivors = []
for v in (1,2):
    for a in range(-7,8):
        for e in range(-7,8):
            for b in range(-23,24):
                c = (1,a,b,-a-e,v-2-b,e,1)
                counts[v,"box"] += 1
                if c == c[::-1]:
                    continue
                counts[v,"nonreciprocal"] += 1
                if not outside_three_fifths(c):
                    continue
                counts[v,"radius"] += 1
                f = s.Poly.from_list(c,x,domain=s.ZZ)
                if f.intervals():
                    continue
                counts[v,"no_real"] += 1
                if not f.is_irreducible:
                    continue
                counts[v,"irreducible"] += 1
                survivors.append((c,*cutoffs(c)))

print("endpoint-box counts:", sorted(counts.items()), flush=True)
print("largest cutoffs for twice phi/2^omega:", 
      [max(survivors,key=lambda row:row[i]) for i in (1,2)], flush=True)

K = max(y for _,_,y in survivors)
primes = list(s.primerange(3,2*K+2))
rows = []
def oddparts(j,cost,fac,start):
    if j>1:
        rows.append((cost,j,fac))
    for i in range(start,len(primes)):
        p = primes[i]
        h,k = cost*((p-1)//2),j*p
        if h>K:
            break
        while h<=K:
            oddparts(k,h,fac+(p,),i+1)
            h,k = h*p,k*p

oddparts(1,2,(),0)
j,h = 2,1
while h<=K:
    oddparts(j,h,(2,),0)
    j,h = j*2,h*2
rows.sort()
assert len({j for _,j,_ in rows})==len(rows)
costs = [h for h,_,_ in rows]
maxj = max(j for _,j,_ in rows)
print("union of windows:",len(rows),"indices; largest index",maxj,flush=True)

def mobparts(j,fac):
    pos,neg = [j],[]
    for p in fac:
        pos,neg = pos+[d//p for d in neg],neg+[d//p for d in pos]
    return pos,neg

def endpoints(j,fac):
    plus = fac[0] if len(fac)==1 else 1
    if j==2:
        minus = 0
    elif j%2:
        minus = 1
    elif j%4==0:
        minus = plus
    else:
        minus = fac[1] if len(fac)==2 else 1
    return plus,minus

data = [(h,j,h*(1<<len(ps))//2,*endpoints(j,ps),*mobparts(j,ps))
        for h,j,ps in rows]

def evalf(c,t):
    v = 0
    for a in c:
        v = v*t+a
    return v

def fingerprint_point(c):
    for t in range(32,192):
        p = evalf(c,t)
        if p>maxj and s.isprime(p):
            return t,p
    for t in range(32,256):
        p = max(s.factorint(evalf(c,t)))
        if p>maxj:
            return t,int(p)
    raise ArithmeticError(("no fingerprint prime",c))

@lru_cache(None)
def cyclo(j):
    from sympy.polys.specialpolys import dup_zz_cyclotomic_poly
    return s.Poly.from_list(dup_zz_cyclotomic_poly(j,s.ZZ),x,domain=s.ZZ)

stats = Counter()
for c,A,L in survivors:
    t,p = fingerprint_point(c)
    assert evalf(c,t)%p==0
    it = pow(t,-1,p)
    cache = {}
    seen = defaultdict(list)
    v = sum(c)
    for h,j,phi,jp,jm,pos,neg in data[:bisect_right(costs,L)]:
        num,den,mult = 1,1,0
        for ds,sign in ((pos,1),(neg,-1)):
            for d in ds:
                if d not in cache:
                    w = (pow(t,d,p)-1)%p
                    # At a zero, use the leading Taylor coefficient instead;
                    # p>maxj makes each such zero simple.
                    cache[d] = (w,0) if w else (d*it%p,1)
                w,z = cache[d]
                mult += sign*z
                if sign==1:
                    num = num*w%p
                else:
                    den = den*w%p
        assert mult>=0
        r = 0 if mult else num*pow(den,-1,p)%p
        stats["fingerprints"] += 1
        for k,g,kphi,kp,km in seen.get((-r)%p,()):
            if phi==kphi or (jp+kp)%v or (jm+km)%v:
                continue
            n,m = sorted((j,k))
            ratio = m%n==0 and len(s.factorint(m//n))==1
            if not ratio and max(h,g)>A:
                continue
            stats["eligible fingerprint matches"] += 1
            f = s.Poly.from_list(c,x,domain=s.ZZ)
            rn,rm = cyclo(n).rem(f),cyclo(m).rem(f)
            if not (rn+rm).is_zero:
                continue
            S = cyclo(n)+cyclo(m)
            delta = abs(phi-kphi)
            C = S.gcd(s.Poly(x**delta-1,x,domain=s.ZZ))
            Q = S.exquo(C*f)
            assert S==C*f*Q and Q.degree()>0 and abs(Q.TC())==2
            stats["certified hits"] += 1
            print("COUNTEREXAMPLE:",n,m,"f",c,"C",C.as_expr(),"Q",Q.as_expr(),flush=True)
        seen[r].append((j,h,phi,jp,jm))
print("completed both f(1)=f(-1) in {1,2} classes, including exceptional S endpoints satisfying divisibility")
print(dict(stats),"certified hits:",stats["certified hits"])
```
