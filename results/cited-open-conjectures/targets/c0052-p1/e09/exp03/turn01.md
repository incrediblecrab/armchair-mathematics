```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb, gcd
import sys

sys.set_int_max_str_digits(0)

@cache
def column(a, r, h):
    b = a + r - 2*h
    if b < 0:
        return b, 0, 0
    return b, comb(b+h, h), comb(b+h-1, h-1) if h else 0

def insert(F, r):
    # [u^r] F(U,V,W), starting from the single root of weight x.
    out = defaultdict(int)
    if r == 1:
        for (a,b,c), n in F.items():
            if a: out[a-1,b+1,c+1] += n*a
            if b: out[a+1,b-1,c+1] += n*b
            if c: out[a+1,b+1,c-1] += n*c
    else:
        hs = [(i,j,r-i-j) for i in range(r+1) for j in range(r-i+1)]
        for (a,b,c), n in F.items():
            for i,j,k in hs:
                x,A,P = column(a,r,i)
                y,B,Q = column(b,r,j)
                z,C,R = column(c,r,k)
                w = A*B*C - A*Q*R - P*B*R - P*Q*C - 2*P*Q*R
                if w:
                    assert w > 0 and min(x,y,z) >= 0
                    out[x,y,z] += n*w
    return out

def raw(word):
    F = {(1,0,0): 1}
    q = total = 1
    for r in word:
        F = insert(F,r)
        total *= q*comb(q+2*r,r)//(q+2*r)
        q += r
        assert sum(F.values()) == total
    return F

# Independent check on an actual prefix, enumerating plane trees as nested tuples.
def attach(T, label):
    a, children = T
    yield a, children + ((label,()),)
    for j,ch in enumerate(children):
        for new in attach(ch,label):
            yield a, children[:j] + (new,) + children[j+1:]

def stat(T, level=0):
    children = T[1]
    result = [0,0,0]
    result[2 if len(children)%2 else level%2] = 1
    for ch in children:
        for j,n in enumerate(stat(ch,level+1)):
            result[j] += n
    return tuple(result)

prefix = (1,1,1,3)
trees = {(0,())}
for label,r in enumerate(prefix,1):
    for _ in range(r):
        trees = {U for T in trees for U in attach(T,label)}
assert Counter(map(stat,trees)) == raw(prefix)
print("Direct prefix check:", prefix, len(trees), "trees", flush=True)

@cache
def transform(d,j):
    # [v^(2h)] (1+v)^j (1-v)^(d-j), h=0,...,5.
    return tuple(sum((-1)**(n-k)*comb(j,k)*comb(d-j,n-k)
                     for k in range(max(0,n-d+j),min(j,n)+1))
                 for n in range(0,11,2))

def gamma(row):
    d = len(row)-1
    g = []
    for k in range(d//2+1):
        g.append(row[k] - sum(a*comb(d-2*j,k-j) for j,a in enumerate(g)))
    return g

counts = defaultdict(lambda: [0,0,0])
slices = Counter()
singular = defaultdict(set)
bounds = {}
first_failure = None

def record(key, value):
    counts[key][1+(value>0)-(value<0)] += 1

def test(N,a,b,i,row):
    global first_failure
    d = len(row)-1
    tag = (N, "interior" if i else "i=0")
    slices[tag] += 1
    assert row == row[::-1]
    rawC = [sum(n*transform(d,j)[h] for j,n in enumerate(row)) for h in range(6)]
    g = gamma(row)
    weights = [n << (d-2*j) for j,n in enumerate(g)]
    assert min(g) >= 0 and rawC == [
        (-1)**h * sum(weights[j]*comb(j,h) for j in range(h,len(g)))
        for h in range(6)]
    div = gcd(*rawC)
    B = [x//div for x in rawC]
    D = B[0]
    powers = [D**j for j in range(6)]
    # F[h] = D^h s_h, using C' = C (log C)' in the variable v^2.
    F = [d//2]
    for h in range(1,6):
        F.append(-h*B[h]*powers[h-1] -
                 sum(B[k]*powers[k-1]*F[h-k] for k in range(1,h)))

    def witness(kind,indices,value,exponent):
        global first_failure
        if value < 0 and first_failure is None:
            first_failure = (N,a,b,i,kind,indices,Fraction(value,D**exponent),row,g)

    for h in range(6):
        for k in range(6-h):
            v = sum((-1)**j*comb(k,j)*F[h+j]*powers[k-j] for j in range(k+1))
            record(tag+("finite differences",),v)
            witness("finite difference",(h,k),v,h+k)

    for name,seq in (("H1",F[1:]), ("H0-H1",[D*F[j]-F[j+1] for j in range(5)])):
        x,y,z,u,v = seq
        det = x*(z*v-u*u) - y*(y*v-z*u) + z*(y*u-z*z)
        minors = [((0,),x),((1,),z),((2,),v),((0,1),x*z-y*y),
                  ((0,2),x*v-z*z),((1,2),z*v-u*u),((0,1,2),det)]
        for I,val in minors:
            record(tag+(name,),val)
            witness(name,I,val,len(I)+2*sum(I))
        if not det:
            singular[tag+(name,)].add(d)
        # Exact bins of width 10^-12 for det / product of diagonal entries.
        if i and d >= 6 and x*z*v > 0:
            val = (10**12*det//(x*z*v),a,b,i)
            for region in ("degree>=6", "midpoint") if i == N//4 else ("degree>=6",):
                key = (N,name,region)
                lo,hi = bounds.get(key,(val,val))
                bounds[key] = (min(lo,val),max(hi,val))

for scale in (1,2):
    L,K = 24*scale,16*scale
    N = L+3*K
    m = N//2
    for a in (3*scale,12*scale,21*scale):
        for b in (2*scale,8*scale,14*scale):
            word = (1,)*a+(3,)*b+(1,)*(L-a)+(3,)*(K-b)
            F = raw(word)
            rows = [[0]*(m-i+1) for i in range(m+1)]
            for (x,y,z),n in F.items():
                assert x%2 == 1 and y%2 == z%2 == 0 and x+y+z == N+1
                rows[x//2][y//2] += n
            assert rows[m] == [0] and all(any(row) for row in rows[:m])
            for i,row in enumerate(rows[:m]):
                test(N,a,b,i,row)
    print("Completed N =", N, flush=True)

print("Slices:", sorted(slices.items()))
print("Counts in order (negative, zero, positive):")
for key in sorted(counts):
    print(key, counts[key])
print("Degrees with zero 3x3 determinant:", sorted((k,sorted(v)) for k,v in singular.items()))
print("Normalized determinant extrema (floor(10^12 * ratio), actual a,b,i):")
for key in sorted(bounds):
    print(key,bounds[key])

if first_failure is None:
    print("NO MOMENT OBSTRUCTION")
else:
    from sympy import Poly, symbols
    N,a,b,i,kind,I,val,row,g = first_failure
    print("OBSTRUCTION: N,a,b,i =", (N,a,b,i), kind,I,val)
    print("Slice coefficients in ascending order:",row,flush=True)
    t = symbols("t")
    G = Poly.from_list(g[::-1], gens=t, domain="ZZ")
    zero = next(j for j,c in enumerate(g) if c)
    d = len(row)-1
    at_minus_one = d-2*G.degree()
    G = G.exquo(Poly(t**zero,t,domain="ZZ"))
    negative_gamma = 0
    for fac,mult in G.sqf_list()[1]:
        chain = [fac,fac.diff()]
        while chain[-1].degree() > 0:
            A,B = chain[-2:]
            R = -A.prem(B if B.LC()>0 else -B)
            assert not R.is_zero
            chain.append(R.primitive()[1])
        def variations(values):
            signs = [1 if v>0 else -1 for v in values if v]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        left = variations([p.LC()*(-1)**p.degree() for p in chain])
        right = variations([p.TC() for p in chain])
        negative_gamma += mult*(left-right)
        print("Gamma factor degree, multiplicity, Sturm V(-inf), V(0):",
              fac.degree(),mult,left,right)
    real = zero + at_minus_one + 2*negative_gamma
    print("Slice degree, real roots with multiplicity, nonreal roots:",
          d-zero,real,d-zero-real)
```
