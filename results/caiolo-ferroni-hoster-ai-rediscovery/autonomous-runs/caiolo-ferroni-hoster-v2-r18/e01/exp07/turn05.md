```python
from math import comb
from functools import cache
from fractions import Fraction

R = 40

@cache
def S(i,k):
    if i == k: return 1
    if not 1 <= k < i: return 0
    return S(i-1,k-1) + k*S(i-1,k)

@cache
def C(n,k):
    return comb(n,k)

def plus(v,h,c):
    for j,z in enumerate(h):
        v[j] += c*z

def mirror(U,D):
    # For symmetric h of degree j, (1-x)[D-j+1]_x h = h - x^(D+1)h(1/x).
    left = []
    z = 0
    for j in range(D//2+1):
        z += U[j] - (U[D+1-j] if j else 0)
        left.append(z)
    return tuple(left + (left[::-1] if D%2 else left[-2::-1]))

@cache
def gamma_weights(d):
    return [[C(d-2*j,i-j) for j in range(i)] for i in range(d//2+1)]

def gamma(h):
    g = []
    for i,ws in enumerate(gamma_weights(len(h)-1)):
        g.append(h[i]-sum(a*b for a,b in zip(ws,g)))
    return tuple(g)

def split_table(p):
    # Q[a,b] is the sum of F*_{0,w} for flats w absorbing exactly a
    # prescribed set of b leaves, with a clique mergers. Separate the
    # Stirling transform in the clique coordinate from the binomial one.
    Q = {}
    for a in range(min(p,R)):
        k = p-a
        weights = [(-1)**(a-s+1)*S(p-s,k) for s in range(a)]
        powers = [(-k)**j for j in range(R-a)]
        tail = []
        for b in range(R-a):
            D = a+b
            A = [0]*(D+1)
            for s,w in enumerate(weights):
                plus(A,Q[s,b],w)
            U = A[:]
            for t,h in enumerate(tail):
                plus(U,h,C(b,t)*powers[b-t])
            f = mirror(U,D) if D else (1,)
            Q[a,b] = f
            tail.append(tuple(x-y for x,y in zip(A,f)))
    return Q

B = [(1,)]
for b in range(1,R):
    U = [0]*(b+1)
    for t,h in enumerate(B):
        plus(U,h,(-1)**(b-t+1)*C(b,t))
    B.append(mirror(U,b))

def arm_table(m,tip):
    J = {}
    for b in range(0 if tip else 1,R-1):
        U = [0]*(b+2)
        for t in range(b+1):
            plus(U,B[t],(-1)**(b-t)*C(b,t)*m**t)
        for t,h in J.items():
            plus(U,h,(-1)**(b-t+1)*C(b,t))
        J[b] = mirror(U,b+1)
    return J

def split_rows(p,Q,r):
    rows = []
    for b in range(r):
        U = [0]*r
        for a in range(min(p,r-b)):
            plus(U,Q[a,b],(-1)**(r-a-b+1))
        rows.append(gamma(mirror(U,r-1)))
    return rows

def arm_rows(m,J,r):
    rows = []
    for b in range(r):
        U = [0]*r
        plus(U,B[b],(-1)**(r-b+1)*m**b)
        if b in J and b+1<r:
            plus(U,J[b],(-1)**(r-b))
        rows.append(gamma(mirror(U,r-1)))
    return rows

def shift(cs,s):
    if not s: return cs
    out = []
    for i in range(len(cs)):
        v = list(cs[i])
        for k in range(1,min(s,len(cs)-1-i)+1):
            plus(v,cs[i+k],C(s,k))
        out.append(tuple(v))
    return out

def differences(vs):
    c = []
    while vs:
        c.append(vs[0])
        vs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vs,vs[1:])]
    return c

def newton2(rows):
    return [v for col in zip(*rows) for v in differences(col)]

def evalhom(v,f):
    a,b = f.numerator,f.denominator
    D = len(v)-1
    return sum(c*a**i*b**(D-i) for i,c in enumerate(v))

def certify(groups,r):
    D = (r-1)//2
    bases = [row[0] for row in groups]
    vs = list(dict.fromkeys(v for row in groups for v in row if any(v)))
    assert all(v[0]>0 and v[-1]>0 for v in bases)
    if any(v[0]<0 or v[-1]<0 for v in vs): return None
    if D<2: return ()
    pts = []
    for e in range(-2*r-5,r+4):
        for k in range(16,32):
            f = Fraction(-k*(1<<max(e,0)),1<<max(-e,0))
            a,b = f.numerator,f.denominator
            w = tuple(a**i*b**(D-i) for i in range(D+1))
            sign = (-1)**(len(pts)+1)
            def value(v):
                return sign*sum(a*b for a,b in zip(v,w))
            if all(value(v)>0 for v in bases) and all(value(v)>=0 for v in vs):
                pts.append(f)
                if len(pts)==D-1: return tuple(pts)
    return None

Q = {p:split_table(p) for p in range(1,3*R)}
J = {(m,t):arm_table(m,t) for m in range(2,R+2) for t in (False,True)}
assert shift(split_rows(3,Q[3],7),6)[0] == (3645,172369,641550,161481)
assert shift(arm_rows(2,J[2,False],7),6)[0] == (63,4069,18487,5465)
assert shift(arm_rows(2,J[2,True],7),6)[0] == (64,4121,18623,5465)

for r in range(2,R+1):
    groups = [shift(split_rows(p,Q[p],r),r+1-p) for p in range(1,r+1)]
    groups.append(newton2([split_rows(p,Q[p],r) for p in range(r+1,3*r)]))
    groups += [newton2([shift(arm_rows(m,J[m,t],r),r-1) for m in range(2,r+2)])
               for t in (False,True)]
    pts = certify(groups,r)
    if r==7:
        bases = [row[0] for row in groups]
        vs = [v for row in groups for v in row if any(v)]
        for t,s in [(Fraction(-1,8),-1),(Fraction(-1),1)]:
            print("r=7 simple separator",t,"min signed homogenized value",
                  "over nonzero Newton vectors and bases:",
                  min(s*evalhom(v,t) for v in vs),min(s*evalhom(v,t) for v in bases))
        print("r=7,n=7,m=2 tipless/tipped gamma:",
              [shift(arm_rows(2,J[2,t],7),7)[0] for t in (False,True)])
    if pts is None:
        print("unresolved rank",r,flush=True)
    elif r<=7 or r in (24,30,35,40):
        print("all parameters certified, r =",r,"separators",list(map(str,pts)),flush=True)
    else:
        print("all parameters certified, r =",r,flush=True)
```
