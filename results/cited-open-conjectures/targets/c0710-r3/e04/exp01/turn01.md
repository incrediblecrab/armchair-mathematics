```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
import sympy as sp
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N = 57
def square(n):
    return n >= 0 and isqrt(n)**2 == n

def canonical(I):
    J = tuple((i-min(I))//gcd(*(j-min(I) for j in I)) for i in sorted(I))
    return min(J, tuple(J[-1]-j for j in reversed(J)))

def coefficients(I):
    _, u, v, w = I
    r = (-v*w, -u*w, -u*v)
    A = -sum(r)
    B = sum(s*t for s,t in combinations(r,2))
    C = -prod(r)
    return r,A,B,C

def torsion_possible(I):
    # P=(0,uvw) on y²=prod(x-r). Full rational 2-torsion:
    # Mazur permits individual orders only 1,2,3,4,6,8.
    _,u,v,w = I
    r,A,B,C = coefficients(I)
    m = F(u+v+w,2)
    x = m*m-A
    y = -u*v*w-m*x
    if not y:
        return True
    s = (3*x*x+2*A*x+B)/(2*y)
    z = s*s-A-2*x
    return z == x or z in r

@lru_cache(None)
def chart(p,M):
    return (frozenset(i*i % M for i in range(M)),
            tuple((i*i % M,pow(i,4,M)) for i in range(M)),
            tuple((i*i % M,pow(i,4,M)) for i in range(0,M,p)))

def image_bound(A,B):
    # Standard 2-isogeny descent. A squareclass d in the image needs
    # W²=d*U⁴+A*U²V²+(B/d)*V⁴ with coprime U,V.
    ds = [1]
    for p in sp.factorint(abs(B)):
        ds += [p*d for d in ds]
    ps = sorted(sp.factorint(abs(2*B*(A*A-4*B))))
    mods = []
    for p in ps:
        M = p
        while M <= 2048:
            mods.append((M,p))
            M *= p
    allowed = []
    for d0 in ds:
        for d in (d0,-d0):
            c = B//d
            if square(d) or square(c):
                allowed.append(d)
                continue
            if d < 0 and c < 0 and (A <= 0 or A*A < 4*B):
                continue
            for M,p in sorted(mods):
                R,all_t,nonunits = chart(p,M)
                if (not any((d*t4+A*t2+c)%M in R for t2,t4 in all_t)
                    and not any((c*t4+A*t2+d)%M in R for t2,t4 in nonunits)):
                    break
            else:
                allowed.append(d)
    return tuple(sorted(allowed))

def rank_zero_cert(I):
    if not torsion_possible(I):
        return None
    r,_,_,_ = coefficients(I)
    for i in range(3):
        h,k = [r[i]-r[j] for j in range(3) if j != i]
        g = prod(p**(e//2) for p,e in sp.factorint(gcd(h,k)).items())**2
        h,k = h//g,k//g
        A,B = h+k,h*k
        L = image_bound(A,B)
        if len(L) > 4:
            continue
        R = image_bound(-2*A,A*A-4*B)
        if len(L)*len(R) == 4:  # 2^rank = |im(alpha)|*|im(alpha')|/4
            return A,B,L,R
    return None

X = sp.Symbol("X")
def ratroots(poly):
    return {F(int(t.p),int(t.q)) for t in sp.polys.polytools.ground_roots(poly,X)}

def slopes(I):
    # Exhaust all possible rational torsion orders, not a height search.
    _,u,v,w = I
    r,A,B,C = coefficients(I)
    f = X**3+A*X**2+B*X+C
    order3 = ratroots(3*X**4+4*A*X**3+6*B*X**2+12*C*X+4*A*C-B*B)
    xs = set(map(F,r)) | order3
    for i,t in enumerate(r):
        b = prod(t-r[j] for j in range(3) if i!=j)
        xs.update(t+F(b)/(z-t) for z in order3 if z!=t)
        if square(b):
            for z in (t+isqrt(b),t-isqrt(b)):
                xs.add(F(z))
                xs.update(ratroots(sp.diff(f,X)**2-4*f*(A+2*X+z)))
    ls = {x/(u*v*w) for x in xs}
    return tuple(sorted(l for l in ls if l and all(
        square(l.denominator**2+i*l.numerator*l.denominator)
        and 1+i*l > 0 for i in I)))

short4 = [(0,*c) for c in combinations(range(1,19),3)]
classes = sorted({canonical(I) for I in short4})
certs = {}
lists = {}
for I in classes:
    cert = rank_zero_cert(I)
    if cert is not None:
        certs[I] = cert
        lists[I] = slopes(I)
print("four-shape translated/oriented count, canonical count, torsion-screen passes, rank-zero:",
      len(short4),len(classes),sum(map(torsion_possible,classes)),len(certs))
for I in certs:
    print("CERT",I,"(A,B,alpha_bound,dual_bound)",certs[I],
          "nonzero slopes with positive seed terms",tuple(map(str,lists[I])))

benchmark = [(i,isqrt(1+24*i)) for i in range(N) if square(1+24*i)]
print("benchmark",benchmark)
assert len(benchmark)==12
forbidden = set()
tests = 0
best = -1
for I,ls in lists.items():
    w = I[-1]
    for h in range(1,57//w+1):
        if h*w >= N:
            continue
        for rev in (False,True):
            J = tuple(sorted(h*(w-i if rev else i) for i in I))
            for l0 in ls:
                l = (-l0/(1+w*l0) if rev else l0)/h
                a,q = l.denominator**2,l.numerator*l.denominator
                hit = {i:isqrt(a+q*i) for i in range(J[-1]-56,57) if square(a+q*i)}
                assert set(J) <= hit.keys()
                for s in range(J[-1]-56,1):
                    tests += 1
                    points = [(i-s,y) for i,y in sorted(hit.items()) if s<=i<s+N]
                    best = max(best,len(points))
                    if len(points)>=13:
                        print("WIN N,a,q,indices-and-roots",N,a+q*s,q,points)
                        raise SystemExit
            forbidden.add(J)
short5 = [(0,*c) for c in combinations(range(1,19),4)]
def has_cert(I):
    return any(tuple(x-J[0] for x in J) in forbidden for J in combinations(I,4))
print("five-shapes span<=18 eliminated / total",sum(map(has_cert,short5)),len(short5))
print("distinct forbidden four-shapes incl dilates/reflections",len(forbidden),
      "nonconstant slope-window tests",tests,"largest count",best if tests else None)

clauses = [[1]]
for J in sorted(forbidden):
    clauses.extend([[-(s+i+1) for i in J] for s in range(N-J[-1])])
card = CardEnc.equals(lits=list(range(1,N+1)),bound=13,top_id=N,
                      encoding=EncType.seqcounter)
with Solver(name="g4",bootstrap_with=clauses+card.clauses) as solver:
    sat = solver.solve()
    print("SAT after certified seeds:",sat)
    if sat:
        P = tuple(sorted(v-1 for v in solver.get_model() if 1<=v<=N))
        assert len(P)==13 and P[0]==0 and not has_cert(P)
        U = sorted({canonical(J) for J in combinations(P,5)
                    if J[-1]-J[0]<=18},key=lambda J:(J[-1],J))
        V = sorted({canonical(J) for J in combinations(P,4)
                    if torsion_possible(canonical(J)) and canonical(J) not in certs},
                   key=lambda J:(J[-1],J))
        print("surviving indices (NOT a progression)",P)
        print("unresolved five-shape targets of span<=18",U)
        print("unresolved torsion-compatible four-shape targets",V)
```
