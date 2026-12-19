```python
from itertools import product, combinations_with_replacement
from functools import reduce
from operator import mul
from math import comb
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

# Try to certify the three-bit result for EVERY t >= 64, not just a grid.
# t=2k+e, k=32+x. All profile entries are represented as D_i-2k.
R, x = ring("x", ZZ)
k = x + 32
one = R.one
pairs = list(combinations_with_replacement(range(4), 2))

def profiles(e):
    def lim(i,j):
        return 2*(e-1+max(0,i+j-3))
    def parity_floor(z,i):
        return z-(z-int(i>=2))%2
    hi = [parity_floor(lim(i,i)//2,i) for i in range(4)]
    lo = [parity_floor(min([hi[i]]+[lim(i,j)-hi[j] for j in range(4) if j!=i]),i)
          for i in range(4)]
    assert 64+min(lo)>=0
    feasible = [v for v in product(*(range(l,h+1,2) for l,h in zip(lo,hi)))
                if all(v[i]+v[j]<=lim(i,j) for i,j in pairs)]
    return [v for v in feasible if not any(w!=v and all(a<=b for a,b in zip(v,w))
                                          for w in feasible)]

def prod(items):
    return reduce(mul,items,one)

def certify(e, depth, alpha):
    P = profiles(e)
    M = 4*k+2*e-2  # unmarked private coordinates
    # S=L(M,k), C=binom(M,k). Express all counts in terms of S/C and
    # R_j=binom(M,k+j)/C. T is a common positive denominator for the R_j.
    needed = [-2,-1,0,1]
    for v in P:
        for d in v:
            needed.extend((d//2,d//2-1))
    low, high = max(depth,-min(needed)),max(needed)
    pos = [k+j for j in range(1,high+1)]
    neg = [M-k+j for j in range(1,low+1)]
    T = prod(pos+neg)
    r = {0:T}
    for j in range(1,high+1):
        r[j] = prod([M-k-i for i in range(j)]+pos[j:]+neg)
    for j in range(1,low+1):
        r[-j] = prod([k-i for i in range(j)]+pos+neg[j:])

    # Sum the first depth+1 terms of S/C; bound the remainder by a
    # geometric series using the largest remaining successive ratio.
    G = M-2*k+2*depth+1
    lower = sum(r[-j] for j in range(depth+1))*G
    upper = lower+r[-depth]*(k-depth)
    def check_endpoint(Sscaled):
        def tail(h):
            # L(M,k+h) in units of C/(T*G).
            delta = (sum(r[j] for j in range(1,h+1)) if h>=0
                     else -sum(r[j] for j in range(h+1,1)))
            return Sscaled+G*delta
        def H(d):
            h=d//2
            return 2*tail(h) if d%2 else tail(h)+tail(h-1)
        def lifted(j,h):
            return sum(comb(j,i)*tail(h-i) for i in range(j+1))
        # One explicit product with n=4t+1, including its free coordinate.
        B0 = 2*lifted(2,0)**2 if e==0 else 2*lifted(1,0)*lifted(3,1)
        hs = {d:H(d) for v in P for d in v}
        res=[]
        for D,E in product(P,repeat=2):
            F=sum(comb(3,i)*hs[D[i]]*hs[E[3-i]] for i in range(4))
            diff=alpha.numerator*B0-alpha.denominator*F
            res.append((diff.get((0,),0)>0 and all(z>=0 for z in diff.coeffs()),
                        diff.degree()))
        return res
    # Both B0 and F have the same quadratic leading term in Sscaled
    # (32*Sscaled**2). Thus alpha*B0-F is concave for alpha<=1:
    # strict positivity at the interval endpoints certifies the whole interval.
    out=check_endpoint(lower)+check_endpoint(upper)
    return sum(ok for ok,_ in out),len(out),max(deg for _,deg in out)

for e,alpha in [(0,Fraction(1,2)),(1,Fraction(9,10))]:
    print("parity",e,"nondominated offsets",profiles(e),flush=True)
    for depth in (0,1,2,3,4,6,8,10):
        good,total,degree=certify(e,depth,alpha)
        print("target F/B0 <",alpha,"tail depth",depth,"positive-coefficient certificates",
              good,"of",total,"max degree",degree,flush=True)
        if good==total:
            print("CERTIFIED for all t=2*(32+x)+%d, integer x>=0"%e,flush=True)
            break
```
