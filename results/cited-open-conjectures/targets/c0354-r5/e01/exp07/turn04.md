```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from collections import Counter

# For depth d, upper-bound the private trace count by retaining only losses
# on the complemented seed rectangle. Put C=sum of the d lost layer sizes,
# G=sum of the d gained layers, E=G-C, W=the original private tail.
# The resulting normalized profile is Z+(1+c)1_S-c*1_{bar S}, where
# Z=W/E, c=C/E. Log-concavity gives Z<=c(1+c): successive disjoint
# d-layer sums going down from G,C have ratios <= C/G, so W<=CG/(G-C).
# Thus the two order-dependent allocation tests from turn 3 still suffice.

@cache
def tailrow(m):
    row = [0]
    for j in range(m+1):
        row.append(row[-1]+comb(m,j))
    return row

def low(m,k):
    return tailrow(m)[max(0,min(m+1,k+1))]

def newton(row):
    a = list(row)
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

@cache
def capacity(e,d):
    # e pairs of added coordinates. Prove (w(m+2e,t)-w(m,t))*2^m >= cap*E
    # for every m=t+2r, t=2d+z. Both sides after clearing factorials
    # are polynomials of total degree <=2e in r,z. Nonnegative Newton
    # coefficients suffice on the entire nonnegative INTEGER quadrant.
    if e<d:
        return Fraction(0)
    L = 2*e
    N,D = [],[]
    for r in range(L+1):
        nr,dr = [],[]
        for z in range(L+1):
            t = 2*d+z
            m = t+2*r
            W = low(m,r)
            E = low(m,r+d)-2*W+low(m,r-d)
            extra = low(m+2*e,r+e)-(W<<(2*e))
            # (r+e)! (r+t+e)! / m! times each layer size at r+i
            # equals (r+e)_{e-i} (r+t+e)_{e+i} (falling factorials).
            scale = factorial(r+e)*factorial(r+t+e)
            a,rem = divmod(extra*scale,factorial(m))
            b,rem2 = divmod((E<<(2*e))*scale,factorial(m))
            assert rem==rem2==0 and E>0
            nr.append(a); dr.append(b)
        N.append(newton(nr)); D.append(newton(dr))
    best_n,best_d = None,None
    for j,(col1,col2) in enumerate(zip(zip(*N),zip(*D))):
        for i,(a,b) in enumerate(zip(newton(col1),newton(col2))):
            assert a>=0 and (i+j<=L or a==b==0)
            if b>0 and (best_n is None or a*best_d<best_n*b):
                best_n,best_d = a,b
    return Fraction(best_n,best_d)

bits = 80
unit = 1<<bits
maxs = 21
caps = {(e,d):int(unit*capacity(e,d)) for e in range(maxs//2+1)
        for d in range(1,maxs//2+1)}
print("certified capacities (e=number of pairs; d=2,3,4):")
for e in (2,3,4,6,8,10):
    print(e,[str(capacity(e,d)) for d in (2,3,4)],flush=True)
for d in (1,2):
    for e in ((4,) if d==1 else (24,28,32,36)):
        c = capacity(e,d)
        print("large-block marginal certificate d,e,cap:",d,e,c,flush=True)
        if c>=Fraction(1,2):
            break

counts=Counter()
examples={}
for s in range(2,maxs+1):
    for u in range(1,s//2+1):
        v = s-u
        def interval(b,i,j):
            return low(b,j)-low(b,i-1) if i<=j else 0
        def mass(h,k,H,K):
            return (interval(u,h,H)*interval(v,k,K))<<(bits-s)
        seeds=[]
        for h in range(u+1):
            for k in range(v+1):
                overlap=max(0,2*h-u)+max(0,2*k-v)
                a=mass(h,k,u,v)
                for d in range(1,overlap//2+1):
                    seeds.append((d,h,k,a))
        for l,(d,h,k,a) in enumerate(seeds):
            for f,H,K,b in seeds[l:]:
                if d==f==1:
                    continue
                tag=(s,"two" if min(h,k,H,K)>0 else "other")
                counts[tag,"total"]+=1
                if (not h or not H) and (not k or not K):
                    continue
                L=mass(h,k,u-H,v-K)
                U=mass(max(h,H),max(k,K),u,v)
                need=a+b-2*(U-L)
                needprod=L*unit
                left=right=False
                for e in range(s//2+1):
                    A,B=caps[e,d],caps[s//2-e,f]
                    if A>=a and B>=b:
                        left=right=True
                        break
                    if A+B>=need and A*B>=needprod:
                        left |= A>=a
                        right |= B>=b
                        if left and right:
                            break
                if not(left and right):
                    counts[tag,"unresolved"]+=1
                    examples.setdefault((min(d,f),max(d,f)),
                                        (s,u,v,(d,h,k),(f,H,K),Fraction(a,unit),
                                         Fraction(b,unit),Fraction(L,unit),Fraction(U,unit)))
    print("s",s,"(unresolved,total), both seeds two-block then other:",
          [(counts[(s,k),"unresolved"],counts[(s,k),"total"]) for k in ("two","other")],
          flush=True)
print("totals",sum(v for (k,c),v in counts.items() if c=="unresolved"),
      sum(v for (k,c),v in counts.items() if c=="total"))
print("first residual for first ten depth pairs",sorted(examples.items())[:10])
```
