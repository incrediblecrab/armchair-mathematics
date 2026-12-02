```python
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import comb, gcd
import sympy as S
from sympy.polys.rings import ring

def solver(q):
    @cache
    def choose(n,j):
        if j == 0 or j == n:
            return 1
        return choose(n-1,j-1) + q**j * choose(n-1,j)

    @cache
    def N(k,a,b,u,v,w):
        return choose(k,u)*choose(a,v)*choose(b,w)*q**((k-u)*(v+w))

    @cache
    def H(k,a,b,bottom=False):
        n = k+a+b
        if n == 0:
            return (1,)
        diff = [0]*(n+2)
        for u,v,w in product(range(k+1),range(a+1),range(b+1)):
            d = u+v+w
            if not d or (bottom and v+w == 0):
                continue
            c = (-1)**(d+1)*N(k,a,b,u,v,w)
            for i,z in enumerate(H(k-u,a-v,b-w)):
                term = c*z
                diff[i] = diff[i] + term
                diff[i+d+1] = diff[i+d+1] - term
        p = list(accumulate(diff))
        assert p[n]+(-1)**n == 0 and p[n+1] == 0
        p = tuple(p[:n])
        assert p == p[::-1]
        return p
    return H,N

def gamma(h):
    p = list(h)
    n = len(p)-1
    g = []
    for j in range(n//2+1):
        z = p[j]
        g.append(z)
        for i in range(n-2*j+1):
            p[i+j] = p[i+j] - z*comb(n-2*j,i)
    assert not any(p)
    return g

# Enumerate spans over F2: the low two bits are W and the high bits are the pages.
F = {frozenset({0})}
for v in [4,5,6,7,8,9,10,11]:
    F |= {X | frozenset(y^v for y in X) for X in F}
F = sorted(F,key=len)
def dim(X):
    return len(X).bit_length()-1
def typ(X):
    return dim(X & {0,1,2,3}), int(any(z&4 for z in X)), int(any(z&8 for z in X))
H2,N2 = solver(2)
types = {(s,i,j) for s,i,j in product(range(3),range(2),range(2)) if s==0 or i+j}
assert set(map(typ,F)) == types
for X in F:
    s,i,j = typ(X)
    assert s+i+j == dim(X)
    rows = Counter(typ(Y) for Y in F if X<=Y)
    for S0,I,J in types:
        want = N2(2-s,1-i,1-j,S0-s,I-i,J-j) if S0>=s and I>=i and J>=j else 0
        assert rows[S0,I,J] == want

# Independent Definition 3.1 inversion, using actual intervals and their Mobius numbers.
direct = {F[-1]:(1,)}
for X in reversed(F[:-1]):
    mu = {X:1}
    out = [0]*(4-dim(X))
    for Y in F:
        if not X<Y:
            continue
        mu[Y] = -sum(c for Z,c in mu.items() if Z<Y)
        d = dim(Y)-dim(X)
        dual = [0]*(d+1)
        for Z,c in mu.items():
            if Z<=Y:
                dual[dim(Z)-dim(X)] += (-1)**d*c
        assert sum(dual)==0
        for j,c in enumerate(accumulate(-v for v in dual[:-1])):
            for l,v in enumerate(direct[Y]):
                out[j+l] += c*v
    direct[X] = tuple(out)
assert direct[F[0]] == H2(2,1,1,True)
print("Direct check: flats by rank", sorted(Counter(map(dim,F)).items()),
      "all containment rows agree; H ascending",direct[F[0]],flush=True)

def primitive(p):
    p = list(p)
    while p and p[-1]==0:
        p.pop()
    c = gcd(*p)
    return [v//c for v in p] if c>1 else p

def variations(values):
    signs = [z>0 for z in values if z]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm(p):
    p = primitive(p)
    seq = [p]
    b = primitive([i*p[i] for i in range(1,len(p))])
    while b:
        seq.append(b)
        r = p
        while len(r)>=len(b):
            j = len(r)-len(b)
            c = r[-1]*(1 if b[-1]>0 else -1)
            r = [abs(b[-1])*z for z in r]
            for i,z in enumerate(b):
                r[j+i] -= c*z
            r = primitive(r)
        p,b = b,[-z for z in r]
    return seq

def cert(p):
    seq = sturm(p)
    if len(seq[-1])>1:
        f = S.Poly.from_list(seq[0][::-1],S.Symbol('x'),domain=S.ZZ).sqf_part()
        seq = sturm([int(z) for z in reversed(f.all_coeffs())])
    return (len(seq[0])-1,
            variations(f[-1]*(-1)**(len(f)-1) for f in seq),
            variations(f[0] for f in seq),
            variations(f[-1] for f in seq))

R,Q = ring('q',S.ZZ)
q = S.Symbol('q')
symbolic = gamma(solver(Q)[0](2,4,4,True))
G = [S.Poly.from_dict(dict(R(z)),q,domain=S.ZZ) for z in symbolic]
for j,f in enumerate(G):
    v = min(m[0] for m in f.monoms())
    print("g",j,"= q^",v,"times ascending coefficients",
          [int(f.nth(i)) for i in range(v,f.degree()+1)],flush=True)

e,d,c,b,a = G
I = 12*a*e-3*b*d+c*c
J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
disc = (4*I**3-J**2).exquo_ground(27)
for name,f in [('leading',a),('discriminant',disc),('constant',e)]:
    shift = [int(z) for z in f.shift(2).all_coeffs()]
    changes = variations(shift)
    intervals = f.intervals(inf=2,eps=S.Rational(1,10**6)) if changes or not shift[-1] else []
    print(name,"degree",f.degree(),"value at 2",shift[-1],
          "minimum shifted coefficient",min(shift),"shifted Descartes variations",changes,
          "isolating intervals q>=2",intervals,flush=True)
seed = H2(2,4,4,True)
assert gamma(seed) == [int(f.eval(2)) for f in G]
print("Seed q=2: H ascending",seed,"G ascending",gamma(seed),
      "square-free (degree,V(-inf),V(0),V(+inf)) of G and H",
      cert(gamma(seed)),cert(seed),flush=True)

for q0 in (2,3,4,8,64):
    H = H2 if q0==2 else solver(q0)[0]
    passed = simple = kurtz = 0
    best = None
    for k in range(2,6):
        for a in range(1,9):
            for b in range(a,9):
                h = H(k,a,b,True)
                g = gamma(h)
                while len(g)>1 and not g[-1]:
                    g.pop()
                sf,vm,v0,vp = cert(g)
                m = len(g)-1
                if g[0]<=0 or vm-v0!=sf:
                    print("Candidate",(q0,k,a,b),"exact H ascending",h,
                          "square-free H certificate",cert(h),flush=True)
                    continue
                passed += 1
                simple += (sf==m and len(h)-1-2*m<=1)
                strong = all(z>0 for z in g)
                for i in range(1,m):
                    u,v = g[i]**2,g[i-1]*g[i+1]
                    strong &= u>4*v
                    if v>0 and (best is None or u*best[1]<best[0]*v):
                        best = (u,v,(k,a,b,i))
                kurtz += strong
    u,v,arg = best
    print("q",q0,"strictly negative-rooted",passed,"/144; simple H",simple,
          "strict Kurtz",kurtz,"floor(10^6 * minimum gamma ratio)",10**6*u//v,
          "at (k,a,b,i)",arg,flush=True)
```
