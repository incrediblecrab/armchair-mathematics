```python
from math import comb
from fractions import Fraction as Q
from functools import cache
from collections import defaultdict, Counter

# Add the Boolean Parseval budget to restriction closure. For an indicator
# g of degree <=d, each 2^d ghat(S) is integral: expand the integer Newton
# polynomial in bits after substituting bit=(1+sign)/2. If t=2^d E[g],
# the sum of squares of the nonconstant integers is exactly t*(2^d-t).
# Thus even without knowing n, level sums consume at least their l1 norm.

def run(d):
    N=2**d
    U=tuple(comb(d,i) for i in range(d+1))
    Z=(0,)*(d+1)
    def mul(a,b):
        q=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): q[i+j]+=x*y
        return tuple(q)
    M=[{(1,)}]+[set() for _ in range(d)]
    for h in range(1,d+1):
        for factor in [(1,0),(0,1)]:
            M[h].update(mul(factor,v) for v in M[h-1])
        for r in range(2,h+1,2):
            for k in range(r//2+1):
                c=[int(i==k)+int(i==r+1-k) for i in range(r+2)]
                q=[c[0]]
                for x in c[1:-1]: q.append(x-q[-1])
                assert q[-1]==c[-1]
                M[h].update(mul(q,v) for v in M[h-r])
    def comp(A): return tuple(x-y for x,y in zip(U,A))
    @cache
    def top(A): return sum(A[::2])-sum(A[1::2])
    def glue(A,B):
        out=[A[0]]
        for k in range(1,d+1):
            out.append(A[k]+B[k-1]-out[-1])
        assert out[-1]==B[-1]
        return tuple(out)
    def transform(c,a,b):
        # homogeneous substitution: degree i column (a+bz)^i (b+az)^(d-i)
        return tuple(sum(c[i]*comb(i,h)*comb(d-i,k-h)*a**(i+k-2*h)*b**(d-i-k+2*h)
                         for i in range(d+1)
                         for h in range(max(0,k-d+i),min(k,i)+1))
                     for k in range(d+1))
    # Power-basis scaled level sums are coefficients after substituting
    # (1+z,1-z); no divisions are needed.
    W=[[sum(comb(i,h)*comb(d-i,k-h)*(-1)**(k-h)
            for h in range(max(0,k-d+i),min(i,k)+1))
        for i in range(d+1)] for k in range(d+1)]
    @cache
    def levels(A):
        return tuple(sum(x*y for x,y in zip(A,v)) for v in W)
    def allowed(A):
        t,*v=levels(A)
        return (sum(map(abs,v))<=t*(N-t) and
                (t!=1 or A in M[d]) and (t!=N-1 or comp(A) in M[d]))
    S={U,Z}; F=S.copy()
    for n in range(1,40):
        G=defaultdict(list)
        for A in S: G[top(A)].append(A)
        work=sum(len(G[top(A)]) for A in F)
        if work>8_000_000:
            print("budget cutoff",d,n,len(S),work); break
        new=set()
        for A in F:
            for B in G[top(A)]:
                if A!=B:
                    new.add(glue(A,B)); new.add(glue(B,A))
        new-=S
        new={A for A in new if allowed(A)}
        bad=[]
        for A in new:
            v=transform(A,1,3)
            for j,x in enumerate(v):
                if x<0: bad.append((Q(x,4**d*comb(d,j)),j,A,levels(A)))
        if bad:
            print("first relaxed failure",d,n,"old",len(S),"new",len(new),
                  "negative profile/j pairs",len(bad))
            print("worst",min(bad),"densities",sorted(Counter(t[3][0] for t in bad).items()))
            break
        if not new:
            print("safe fixed point, degree/arity/states",d,n-1,len(S)); break
        S.update(new); F=new

for d in [3,4,5]:
    run(d)
```
