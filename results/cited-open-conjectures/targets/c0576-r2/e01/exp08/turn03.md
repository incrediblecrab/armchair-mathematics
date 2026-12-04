```python
from math import isqrt
from collections import Counter
from fractions import Fraction

# Exhaust all integral heights at a<=60, for EVERY block size n>=3.
# Use the special-plane obstruction b>=2u,u+v discovered in turn 2.
A = 60
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

def scan(n):
    cnt = Counter()
    best = None
    examples = []
    for b in range(A//2+1):  # a>=3b-2u>=2b
        for u in range(b//2+1):
            for v in range(b-u+1):
                for s in range((b-max(u,v))//n+1):
                    for d in range((A-2*b+v)//n+1):
                        c = v+d
                        for t in range(min(c//n,d)+1):
                            emin = max(2*s,s+t)
                            emax = min(s+(A-b)//(2*n),
                                       t+(A-2*c+t)//(2*n))
                            if emin>emax: continue
                            V = 2*(u*u+v*v)+n*n*(5*s*s+t*t)
                            U = 2*(C2(u)+C2(v))+n*n*(5*C2(s)+C2(t))
                            # First a>=1 with C2(a-1)>=U.
                            mid = 1 if U==0 else (3+isqrt(1+8*U))//2
                            mid += C2(mid-1)<U
                            for e in range(emin,emax+1):
                                rows = ((2,u,3,3*b),(2,v,n+2,2*b+n*c),
                                        (5*n*n,s,2*n+1,b+2*n*e),
                                        (n*n,t,2*n+2,2*c+2*n*e))
                                # Skip D=0, which cannot be big.
                                lo = max(1,*(B-(k-1)*w for m,w,k,B in rows))
                                if lo>A: continue
                                cnt["heights"] += 1
                                cnt["divisors"] += A-lo+1
                                g0 = -5*b**3-2*n*c**3-4*n**3*e**3+sum(
                                    m*w*w*(3*B-2*(k-1)*w) for m,w,k,B in rows)
                                f0 = -5*C3(b)-2*n*C3(c)-4*n**3*C3(e)+sum(
                                    m*((B+1)*C2(w)-2*(k-1)*C3(w+1))
                                    for m,w,k,B in rows)
                                # g(a)/a^3 is nondecreasing on this interval:
                                # its derivative has the sign of 2aV-g0.
                                assert 2*lo*V>=g0
                                g = lo**3-3*lo*V+g0
                                if best is None or g*best[1]<best[0]*lo**3:
                                    best = (g,lo**3,(n,lo,b,c,e,u,v,s,t))
                                # Evaluate the exact minimum of f on [lo,A].
                                m = min(A,max(mid,lo))
                                if C3(m-1)-m*U+f0>=0: continue
                                for a in range(lo,A+1):
                                    f = C3(a-1)-a*U+f0
                                    if f>=0: continue
                                    g = a**3-3*a*V+g0
                                    cnt["wrong_sign"] += 1
                                    if g>0:
                                        cnt["both"] += 1
                                        if len(examples)<3:
                                            examples.append((n,a,b,c,e,u,v,s,t,g,f))
    return cnt,best,examples

# Since nd<=a and b+2n(e-s)<=a with e>=2s, we have ne<=a.
# Thus n>A forces d=e=s=t=0. For these heights both cubics and
# the necessary flag bounds are independent of n: c=v cancels the
# n-dependent part of the v-line terms against the 2n c-planes.
tot = Counter()
worst = None
for n in range(3,A+2):
    cnt,best,ex = scan(n)
    tot.update(cnt)
    if worst is None or best[0]*worst[1]<worst[0]*best[1]:
        worst = best
    if n in (3,4,5,8,12,20,40,60,61) or ex:
        print(n,dict(cnt),"min D^3/a^3 =",Fraction(*best[:2]),"examples",ex)
print("totals, counting the infinite tail once:",dict(tot))
print("global minimum D^3/a^3:",Fraction(*worst[:2]),
      "at (n,a,b,c,e,u,v,s,t) =",worst[2])
```
