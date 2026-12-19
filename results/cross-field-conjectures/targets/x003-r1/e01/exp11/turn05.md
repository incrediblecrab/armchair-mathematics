```python
from collections import Counter
from itertools import product

M = ((3,-2,1),(1,3,-2),(-2,1,3))  # columns
reps = [t for t in product((-1,0,1),repeat=3) if t>(0,0,0)]

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def cof(B):
    a,b,c = B
    return cross(b,c),cross(c,a),cross(a,b)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def mv(B,t):
    return tuple(dot(row,t) for row in zip(*B))
def norm(x):
    return sum(map(abs,x))
def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return tuple(v)

def shifts(K):
    I = range(-K,K+1)
    for a,b,c,d,e,f in product(I,repeat=6):
        k = -a-e
        if abs(k)>K:
            continue
        P = a*e+(a+e)*k-b*d
        G,H,J = b*f-c*e,c*d-a*f,(a*e-b*d)*k
        for g in I:
            if f:
                h,rem = divmod(P-c*g,f)
                if rem or abs(h)>K:
                    continue
                hs = (h,)
            elif c*g==P:
                hs = I
            else:
                continue
            for h in hs:
                C = ((a,b,c),(d,e,f),(g,h,k))
                if not G*g+H*h+J and any(x%2 for t in cof(C) for x in t):
                    yield C

def parts(C,S):
    # Coefficients in x=s-S of A=M(sI+C) and its cofactor matrix.
    A = tuple(mv(M,tuple(c+S*(i==j) for i,c in enumerate(col)))
              for j,col in enumerate(zip(*C)))
    mix = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        mix.append(tuple(p+q for p,q in zip(cross(A[j],M[k]),cross(M[j],A[k]))))
    return (A,M),(cof(A),tuple(mix),cof(M))

pc = [t for t in reps if norm(mv(M,t))==6]
dc = [t for t in reps if norm(mv(cof(M),t))==19]

def upper(B,t):
    # Coefficientwise majorant of ||B(x)t||_1 for every real x>=0.
    return tuple(norm(mv(P,t)) for P in B)

def tail(C,S):
    A,B = parts(C,S)
    target = (114*S**3-38*S*S,342*S*S-76*S,342*S-38,114)
    P = [upper(A,t) for t in pc]
    Q = [upper(B,t) for t in dc]
    result = None
    for p,q in product(P,Q):
        gap = tuple(a-b for a,b in zip(target,mul(p,q)))
        if min(gap)>=0:
            if gap[0]>0:
                return "strict throughout"
            if any(gap):
                result = "strict after endpoint"
            elif result is None:
                result = "non-strict"
    return result

Cstar = ((-1,0,1),(-1,0,0),(-1,0,1))

def lower_certificate(C,S):
    A,B = parts(C,S)
    U,V = (6*S-2,6),(19*S*S,38*S,19)
    twice_D = (76*S**3,228*S*S,228*S,76)
    cert = []
    for basis,inverse_numerator,want in ((A,B,U),(B,A,V)):
        # Inverse rows are the other basis's columns divided by D,
        # since cof(cof(A))=det(A)*A. Exclude all |t_i|>=2.
        errors = [mul(want,tuple(abs(P[i][j]) for P in inverse_numerator))
                  for i,j in product(range(3),repeat=2)]
        slack = tuple(d-max(e[k] for e in errors) for k,d in enumerate(twice_D))
        if slack[0]<=0 or min(slack)<0:
            return None
        margins,attain = [],[]
        for t in reps:
            vs = [mv(P,t) for P in basis]
            signs = tuple(next(((v>0)-(v<0) for v in reversed(co) if v),0)
                          for co in zip(*vs))
            # The fixed sign functional is a lower bound on the l1 norm.
            margins.append(tuple(dot(signs,v)-w for v,w in zip(vs,want)))
            if upper(basis,t)==want:
                attain.append(t)
        margin = tuple(map(min,zip(*margins)))
        if min(margin)<0 or not attain:
            return None
        cert.append(dict(box=(1,1,1),inverse_slack=slack,
                         minimum_coefficient_margins=margin,witness_coeff=attain[0]))
    return cert

# Certify the observed envelope simultaneously at infinitely many scales.
counts,exceptions = Counter(),[]
for C in shifts(4):
    S = 64
    while S<=65536:
        kind = tail(C,S)
        if kind is not None:
            counts[S,kind] += 1
            break
        S *= 2
    else:
        exceptions.append(C)
print("Tail certificates (starting scale, strength):",sorted(counts.items()),
      "unresolved:",len(exceptions),exceptions[:2],flush=True)
assert sum(counts.values())+len(exceptions)==14112

for S in range(2,257):
    cert = lower_certificate(Cstar,S)
    if cert is not None:
        print("Explicit shift",Cstar,"certified for every integer s >=",S,
              "F=6s-2; F_cofactor=19s^2; product=3-1/s",
              "primal and scaled-dual certificates:",cert,flush=True)
        break
else:
    raise ArithmeticError("No uniform lower certificate for the explicit shift")
```
