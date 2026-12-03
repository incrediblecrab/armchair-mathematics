```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from collections import Counter

def C(a,b):
    return comb(a,b) if 0 <= b <= a else 0

def test(r,s,T,w,v,L,R0,anchor=False):
    # At repetition b>=0 there are L odd heights left of the cut and
    # R0+2*b to its right. All even heights equal e. The odd heights
    # going out from the cut alternate T-t, T-width+t on each side.
    k = r+s
    e = k-T
    size = r+1
    @cache
    def Q(a,h):
        return tuple(tuple((j,C(r-i,j)*C(s-a+i,h-j))
                           for j in range(max(0,h-(s-a+i)), min(r-i,h)+1))
                     if 0 <= a-i <= s else ()
                     for i in range(size))
    def mv(a,h,y):
        return tuple(sum(z*y[j] for j,z in row) for row in Q(a,h))
    def side(length,width,t,left):
        path = [e]
        for j in range(length):
            if j:
                path.append(e)
            path.append(T-t if j%2==0 else T-width+t)
        a = path[-1]
        y = tuple(int(i==(a if left else 0)) for i in range(size))
        for a,h in reversed(list(zip(path,path[1:]))):
            y = mv(a,h,y)
        return y

    left = [tuple(z*C(r,i)*C(s,e-i) for i,z in enumerate(side(L,w,t,True)))
            for t in range(w+1)]
    lines = [Counter() for _ in range(w+v+1)]
    for u in range(v+1):
        a,h = T-u,T-v+u
        f = side(R0,v,u,False)
        def K(y):
            return mv(e,a,mv(a,e,mv(e,h,mv(h,e,y))))
        assert K(f)==side(R0+2,v,u,False)
        # Candidate eigenvalues; check exact vector identities, so no
        # assumption about a spectrum or extrapolation from ranks is needed.
        eig = sorted({C(k-e-j,a-j)*C(k-a-j,e-j)*C(k-e-j,h-j)*C(k-h-j,e-j)
                      for j in range(min(r,s,e,k-e)+1)})
        powers = [f]
        for _ in eig[1:]:
            powers.append(K(powers[-1]))
        rebuilt = [Fraction(0)]*size
        for lam in eig:
            poly = [1]
            den = 1
            for mu in eig:
                if mu != lam:
                    poly = [b-mu*a for a,b in zip(poly+[0],[0]+poly)]
                    den *= lam-mu
            z = tuple(sum(c*y[i] for c,y in zip(poly,powers)) for i in range(size))
            assert K(z)==tuple(lam*x for x in z)
            for i,x in enumerate(z):
                rebuilt[i] += Fraction(x,den)
            for t,l in enumerate(left):
                lines[t+u][lam] += Fraction(sum(a*b for a,b in zip(l,z)),den)
        assert tuple(rebuilt)==f

    d = lcm(*(x.denominator for line in lines for x in line.values()))
    A = [{a:int(d*x) for a,x in line.items() if x} for line in lines]
    def product_add(out,P,Q,sgn):
        for a,x in P.items():
            for b,y in Q.items():
                out[a*b] += sgn*x*y
    diffs = []
    for l,c,h in zip(A,A[1:],A[2:]):
        p = Counter()
        product_add(p,c,c,1)
        product_add(p,l,h,-1)
        diffs.append({a:x for a,x in p.items() if x})

    # For P(b)=sum c_a a^b, nonnegative descending partial sums of
    # c_a a^B imply P(B+j)>=0 for every j>=0 by summation by parts.
    # A strictly positive full sum also implies strict positivity if
    # B>=1 (then base 0 has weight 0 and positive bases are >=1).
    def tail(P,B,strict):
        acc = 0
        for a in sorted(P,reverse=True):
            acc += P[a]*a**B
            if acc<0:
                return False
        return acc>0 if strict else True
    bound = next((b for b in (1,2,4,8,16,32,64,128,256)
                  if all(tail(p,b,True) for p in A)
                  and all(tail(p,b,False) for p in diffs)),None)
    def values(b):
        out = []
        for p in A:
            q,rem = divmod(sum(x*a**b for a,x in p.items()),d)
            assert rem==0 and q>=0
            out.append(q)
        return out
    for b in range(bound if bound is not None else 257):
        vals = values(b)
        supp = [i for i,x in enumerate(vals) if x]
        if ((supp and len(supp)!=supp[-1]-supp[0]+1) or
            any(y*y<x*z for x,y,z in zip(vals,vals[1:],vals[2:]))):
            n = 2*(L+R0+2*b)-1
            alpha = [e-r if i==1 else e-s if i==n else
                     2*e-k if i%2 else 2*T-w-k if i<2*L else
                     2*T-v-k if i>2*L else 'q' for i in range(1,n+1)]
            print("DEFECT n,r,s,j,alpha,qmin,coeff",n,r,s,2*L,alpha,
                  2*T-k-w-v,list(reversed(vals)),flush=True)
            raise SystemExit
    if anchor:
        assert values(0)==[0,144,576,144]
        print("anchor r,s,T,w,v,L,R0",r,s,T,w,v,L,R0,
              "scale",d,"q descending; scaled coefficient formulas {base:multiplier}",
              A,"tail bound",bound,"values b=0,1,2",[values(b) for b in range(3)],
              flush=True)
    return bound

test(4,4,4,2,1,2,3,True)
for r,s in [(1,1),(1,8),(2,3),(4,4),(4,9),(7,13),(10,10),(12,18)]:
    bounds = Counter()
    for T in sorted({min(r,s),max(1,min(r,s)//2)}):
        for w,v in sorted({(min(T,w),min(T,v)) for w,v in
                           [(1,1),(2,1),(1,3),(3,3),(4,3)]}):
            for L,R0 in [(2,2),(2,3),(3,2),(3,3)]:
                bounds[test(r,s,T,w,v,L,R0)] += 1
    print("r,s",r,s,"unbounded-rank slice families by tail bound (None=finite checks only):",
          dict(bounds),flush=True)
```
