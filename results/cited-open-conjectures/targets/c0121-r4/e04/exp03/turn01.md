```python
from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations
from math import comb, gcd, lcm
from scipy.optimize import linprog

T = ((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11),(9,12))
factors = ((1,4),(4,7),(7,10),(1,10),(1,7),(4,7))
alpha = (-1,0,-2,-1,1,-2,-2,-3,0,-1)
n = len(T)
zero = (0,)*n
unit = [tuple(int(i == j) for i in range(n)) for j in range(n)]
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))

@cache
def p(a,b):
    if a > b: return p(b,a)
    if b-a in (1,12): return {zero:1}
    if (a,b) in T: return {unit[T.index((a,b))]:1}
    j,(c,d) = next((j,(c,d)) for j,(c,d) in enumerate(T)
                   if a<c<b<d or c<a<d<b)
    out = Counter()
    for P,Q in ((p(a,c),p(b,d)),(p(a,d),p(b,c))):
        for x,s in P.items():
            for y,t in Q.items():
                out[sub(add(x,y),unit[j])] += s*t
    return out

polys = [p(*f) for f in factors]
origins = [min(P) for P in polys]
u,v = origins[3:5]
c,d = polys[3][u],polys[4][v]
print("u,c; v,d:", u,c,v,d, flush=True)
assert c == d == 1
steps = [{sub(x,o):s for x,s in P.items()} for P,o in zip(polys,origins)]
targets = [sub(add(alpha,tuple(i*t for t in unit[3])),reduce(add,origins,zero))
           for i in (-1,0,1)]
S = sorted(set().union(*(P.keys() for P in steps)) - {zero})

# All computations below are integer. LP only proposes pruning weights;
# exact checks certify that pruning cannot discard a contributing term.
def weight(rhs):
    res = linprog(targets[1], A_ub=[[-x for x in s] for s in S],
                  b_ub=[-b for b in rhs], bounds=(None,None), method="highs")
    assert res.success, res.message
    f = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
    den = lcm(*(t.denominator for t in f))
    z = [int(t*den) for t in f]
    g = reduce(gcd,z,0)
    w = tuple(t//g for t in z)
    assert all(dot(w,s) >= int(b > 0) for s,b in zip(S,rhs))
    return w

w = weight([1]*len(S))
W = {w}
for j in range(len(S)):
    W.add(weight([int(i==j) for i in range(len(S))]))
# These additional forms, together with w, separate all Laurent exponents.
m = max(abs(x) for s in S for x in s)
W.update(tuple(m*a+b for a,b in zip(w,e)) for e in unit)
W = sorted(W)
assert all(dot(z,s)>=0 for z in W for s in S)
caps = [max(dot(z,t) for t in targets) for z in W]
assert all(dot(z,t)>=0 for z in W for t in targets)
print("positive weight, budgets:",w,[dot(w,t) for t in targets], flush=True)

# Pack nonnegative weights. Guard bits test all truncation bounds at once.
bits = max(2,(2*max(caps)).bit_length()+1)
guard = 1 << (bits-1)
def pack(values): return sum(x << (bits*i) for i,x in enumerate(values))
mask = pack([guard]*len(W))
bias = pack([guard-1-cap for cap in caps])
def code(x): return pack([dot(z,x) for z in W])
def fits(x): return not ((x+bias) & mask)
def encode(P):
    return {code(x):s for x,s in P.items()
            if all(dot(z,x)<=cap for z,cap in zip(W,caps))}
def mul(A,B):
    C = {}
    for x,s in A.items():
        for y,t in B.items():
            z = x+y
            if fits(z): C[z] = C.get(z,0)+s*t
    return C

atoms = [encode(P) for P in steps]
H = {0:1}
for P in atoms: H = mul(H,P)
F,G = [{x:s for x,s in atoms[j].items() if x} for j in (3,4)]
tc = list(map(code,targets))
h = [dict() for _ in tc]
k = 0
while H:
    Q,l = H,0
    while Q:
        for i,t in enumerate(tc):
            if t in Q: h[i][k,l] = Q[t]
        Q,l = mul(Q,G),l+1
    H,k = mul(H,F),k+1
assert [P[0,0] for P in h] == [8,216,36]
for i,P in zip((-1,0,1),h):
    print("h",i,"nonzeros",len(P),"rows (k: coefficients from l=0):")
    for k in sorted({k for k,l in P}):
        print(k,[P.get((k,l),0) for l in range(1+max(l for K,l in P if K==k))])

def coeff(P,U,V):
    return sum(s*comb(U,k)*comb(V,l) for (k,l),s in P.items())
def triple(U,V): return tuple(coeff(P,U,V) for P in h)
def det(U,V):
    A,B,C = triple(U,V)
    return B*B-A*C
print("mixed check U=V=1:",triple(1,1),det(1,1))

# Exact bivariate Newton expansion of the entire determinant, not a grid test.
K = 2*max(k for P in h for k,l in P)
L = 2*max(l for P in h for k,l in P)
def differences(row):
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out
rows = [differences([det(U,V) for V in range(L+1)]) for U in range(K+1)]
N = {(k,l):s for l in range(L+1)
     for k,s in enumerate(differences([row[l] for row in rows])) if s}
neg = [(ij,s) for ij,s in N.items() if s<0]
print("det Newton: degrees",K,L,"nonzeros",len(N),"constant",N[0,0],
      "min nonzero",min(N.values()),"negative count",len(neg),"first negatives",neg[:8])
print("top total-degree Newton entries:",
      sorted((ij,s) for ij,s in N.items() if sum(ij)==max(map(sum,N))))

# Only actual upper-hull ties can change a weighted degree.
cuts = {Fraction(0),Fraction(1)}
def face(P,a):
    d = max(a*k+(1-a)*l for k,l in P)
    return d,sorted((k,l) for k,l in P if a*k+(1-a)*l==d)
for P in h:
    for (k,l),(r,s) in combinations(P,2):
        den = k-r+s-l
        if den:
            a = Fraction(s-l,den)
            if 0<a<1 and a*k+(1-a)*l == face(P,a)[0]: cuts.add(a)
cuts = sorted(cuts)
for a in sorted(set(cuts)|{(x+y)/2 for x,y in zip(cuts,cuts[1:])}):
    faces = [face(P,a) for P in h]
    print("a",a,"degree gap",2*faces[1][0]-faces[0][0]-faces[2][0],
          "maximizers",[f for _,f in faces])
```
