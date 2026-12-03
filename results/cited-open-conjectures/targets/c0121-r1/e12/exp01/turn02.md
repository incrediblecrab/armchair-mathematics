```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial

# Independent Ptolemy expansion, using only the eight diagonals of the flipped seed.
T = ((0,2),(0,3),(0,4),(4,6),(0,6),(0,7),(0,8),(0,9))
zero = (0,)*8
unit = [tuple(int(i == j) for i in range(8)) for j in range(8)]

def multiply(P,Q):
    out = defaultdict(int)
    for x,c in P.items():
        for y,d in Q.items():
            out[tuple(i+j for i,j in zip(x,y))] += c*d
    return dict(out)

@lru_cache(None)
def diagonal(i,j):
    if i > j:
        return diagonal(j,i)
    if j == i+1 or (i,j) == (0,10):
        return {zero:1}
    if (i,j) in T:
        return {unit[T.index((i,j))]:1}
    e,(l,h) = next((e,(l,h)) for e,(l,h) in enumerate(T)
                   if i<l<j<h or l<i<h<j)
    out = defaultdict(int)
    for pairs in (((i,l),(j,h)),((i,h),(j,l))):
        for x,c in multiply(*(diagonal(*pair) for pair in pairs)).items():
            out[x[:e]+(x[e]-1,)+x[e+1:]] += c
    return dict(out)

def fall(n,k):
    return factorial(n)//factorial(n-k) if n >= k else 0

def check(powers):
    a,b,c,d = powers
    D,N = sum(powers),a+b
    P = {zero:1}
    for ij,p in zip(((2,5),(5,10),(2,10),(1,10)),powers):
        factor = diagonal(*ij)
        for _ in range(p):
            P = multiply(P,factor)

    planes = defaultdict(dict)
    for (x2,x3,q,r,v,x7,x8,x9),val in P.items():
        planes[x2,x3,r,x7,x8,x9][q,v] = val

    # Check the factorization of each entire plane, including points outside
    # its actual support. The quotient G is independent of the tail index j.
    checked = 0
    for (x2,x3,r,x7,x8,x9),actual in planes.items():
        s2,A,s7,s8,s9 = a+c-x2,-x3,-x7,-x8,-x9
        B,S = s7+s9,N+r
        k1 = D-S-B-A
        k2,k3 = s2-k1,A-s2+k1
        H = [comb(S,h)*fall(A+h,a)*fall(B+S-h,b) for h in range(S+1)]
        G = H[:]
        if r > 0:
            for _ in range(r):
                quotient = [G[0]]
                for coef in G[1:-1]:
                    quotient.append(coef-quotient[-1])
                assert quotient[-1] == G[-1]
                G = quotient
        else:
            for _ in range(-r):
                G = [i+j for i,j in zip(G+[0],[0]+G)]
        assert len(G) == N+1 and min(G) >= 0
        K = Fraction(fall(D-k1-N,c)*factorial(d),
                     factorial(k1)*factorial(k2)*factorial(k3)*
                     factorial(S)*factorial(s7)*factorial(s9))
        expected = {}
        for j in range(s7+1):
            t = s8-s7+j
            if 0 <= t <= s9:
                tail = comb(s7,j)*comb(s9,t)
                for u,g in enumerate(G):
                    if g:
                        coef = K*g*tail
                        assert coef.denominator == 1
                        expected[-k3-r-u,-j-S+u] = coef.numerator
        assert expected == actual, (powers,(x2,x3,r,x7,x8,x9))
        checked += len(expected)
    assert checked == len(P)

    totals = [0,0,0,0]
    for axis in range(8):
        lines = defaultdict(dict)
        for x,val in P.items():
            lines[x[:axis]+x[axis+1:]][x[axis]] = val
        best = None
        for line in lines.values():
            lo,hi = min(line),max(line)
            values = [line.get(k,0) for k in range(lo,hi+1)]
            totals[0] += 1
            peak = values.index(max(values))
            if (any(i>j for i,j in zip(values[:peak],values[1:peak+1])) or
                any(i<j for i,j in zip(values[peak:],values[peak+1:]))):
                totals[3] += 1
                print("unimodality failure",powers,axis,line,flush=True)
                break
            for l,x,z in zip(values,values[1:],values[2:]):
                totals[1] += 1
                if x*x < l*z:
                    totals[2] += 1
                    print("LC failure",powers,axis,line,flush=True)
                    break
                if l*z and (best is None or x*x*best.denominator < l*z*best.numerator):
                    best = Fraction(x*x,l*z)
        print("axis",T[axis],"rows",len(lines),"min ratio",best)
    print("powers",powers,"distinct monomials",len(P),"exact planes verified",len(planes),
          "(rows,midpoints,LC failures,unimodality failures)",totals,flush=True)

for powers in ((2,3,4,1),(3,2,4,2)):
    check(powers)
```
