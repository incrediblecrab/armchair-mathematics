```python
from math import comb, gcd, lcm
from functools import reduce
from fractions import Fraction

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = reduce(gcd, p)
    return [v // d for v in p]

def refined(q, R):
    # A[m,k]: no initial descent; T[m,k]: initial descent allowed.
    # Both require stable descents, first value k+1, and give weight
    # q^(binom(m,2)-inv(w)) * t^des(w).
    A = T = [[1]]
    for m in range(2, R+1):
        width = m//2+1
        suf = [0]*width
        pre = [0]*width
        for p in T:
            for i,v in enumerate(p):
                suf[i] += v
        U, V = [], []
        for k in range(m):
            w = q**(m-1-k)
            U.append([w*v for v in suf])
            V.append([w*(v + (pre[i-1] if i else 0)) for i,v in enumerate(suf)])
            if k < m-1:
                for i,v in enumerate(T[k]):
                    suf[i] -= v
                for i,v in enumerate(A[k]):
                    pre[i] += v
        A, T = U, V
        yield m, A

def gaussian(n,j,q):
    a=b=1
    for i in range(j):
        a *= q**(n-i)-1
        b *= q**(j-i)-1
    return a//b

def evaluate(p,s):
    # Sign at t=-s/(1-s), homogenized so s=1 is also usable.
    a,b = -s.numerator, s.denominator-s.numerator
    v, power = p[-1], 1
    for c in reversed(p[:-1]):
        power *= b
        v = v*a+c*power
    return v

def variation(v):
    signs = [x>0 for x in v if x]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def split(v,b):
    # de Casteljau subdivision at 1/b, keeping integer Bernstein data.
    m = len(v)-1
    L,R = [],[]
    for i in range(m+1):
        w = b**(m-i)
        L.append(v[0]*w)
        R.append(v[-1]*w)
        v = [(b-1)*a+c for a,c in zip(v,v[1:])]
    return L,R[::-1]

def certify(A):
    P = [p for a in A if (p:=primitive(a))]
    m = len(P[0])-1
    assert all(len(p)==m+1 and min(p)>=0 for p in P)
    assert P[0][0]>0
    l = lcm(*(comb(m,i) for i in range(m+1)))
    v = [(-1)**i*c*(l//comb(m,i)) for i,c in enumerate(P[0])]
    cuts = []
    def visit(v,lo,hi,depth):
        changes = variation(v)
        if changes==0:
            return
        if changes==1:
            sign = 1 if v[-1]>0 else -1
            if all(sign*evaluate(p,hi)>0 for p in P):
                cuts.append(hi)
                return
        if depth>=72:
            raise ArithmeticError(("no common cut found",lo,hi))
        for b in range(2,m+3):
            L,R = split(v,b)
            if L[-1]:
                break
        else:
            raise AssertionError("all candidate split points are roots")
        mid = lo+(hi-lo)/b
        visit(L,lo,mid,depth+1)
        visit(R,mid,hi,depth+1)
    visit(v,Fraction(0),Fraction(1),0)
    assert len(cuts)==m and all(a<b for a,b in zip(cuts,cuts[1:]))
    for j,s in enumerate(cuts,1):
        assert all((-1)**j*evaluate(p,s)>0 for p in P)
    return cuts

# For S subset [r-1], flag beta(S) is sum q^inv over n-permutations
# with descent set exactly S (Gaussian multinomial plus inclusion-exclusion).
# Positions r,...,n form an increasing tail. If w(r)=k+1, all smaller
# values occur before r, so k+1 is also its standardized prefix rank.
# Choosing the other r-1-k prefix values contributes the Gaussian below;
# reversing the standardized r-prefix turns stable ascents into stable
# descents with the first descent forbidden. Thus gamma is a positive
# combination of A[r,k] for EVERY n>=r, with no interpolation in n.
for q,R in ((2,96),(3,72),(4,72)):
    passed=[]
    maxbits=0
    for r,A in refined(q,R):
        if r<5:
            continue
        if (q,r)==(2,7):
            g=[sum(gaussian(10-k-1,r-k-1,q)*p[i] for k,p in enumerate(A))
               for i in range((r-1)//2+1)]
            assert g == [1652629176320,11362800165888,12066048256224,1152808695400]
        try:
            cuts=certify(A)
        except (ArithmeticError,AssertionError) as err:
            print("UNCERTIFIED",q,r,repr(err),flush=True)
            break
        passed.append(r)
        maxbits=max(maxbits,max(s.denominator.bit_length() for s in cuts))
        if (q,r)==(2,7):
            print("q=2 r=7 common cuts in t, starting from 0:",
                  [str(-s/(1-s)) if s!=1 else "-infinity" for s in cuts],flush=True)
        if r%16==0 or r==R:
            print("q",q,"certified all n>=r, every r from",passed[0],"through",r,
                  "max separator denominator bits in s",maxbits,flush=True)
```
