```python
from collections import defaultdict, deque, Counter
from functools import lru_cache
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

q = S.symbols("q")
I = S.eye(4)
A = S.Matrix([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
tau = I[:,[2,1,3,0]]
ref = [I-I[:,i]*A[i,:] for i in range(4)]
W = {tuple(I):I}
queue = deque([I])
while queue:
    w = queue.popleft()
    for r in ref:
        v = w*r
        if tuple(v) not in W:
            W[tuple(v)] = v
            queue.append(v)
pairs = [(w,w.inv()) for w in W.values()]
def pos(a):
    t = tuple(a)
    return t if next(x for x in t if x)>0 else tuple(-x for x in t)

refl = {pos(A[0,:]*w): v*ref[0]*w for w,v in pairs}
roots = sorted(refl)
remaining = {tuple(w*tau):w*tau for w in W.values()}
reps = []
while remaining:
    u = next(iter(remaining.values()))
    orbit = {tuple(w*u*v) for w,v in pairs}
    reps.append((u,192//len(orbit)))
    for k in orbit: del remaining[k]

def cycles(perm):
    left = set(range(len(perm)))
    ans = []
    while left:
        j = next(iter(left))
        c = []
        while j in left:
            left.remove(j)
            c.append(j)
            j = perm[j]
        ans.append(c)
    return ans

@lru_cache(None)
def rootdata(sub):
    P = [roots[j] for j in sub]
    simple = [a for a in P if not any(tuple(x-y for x,y in zip(a,b)) in P for b in P)]
    R = S.Matrix(P) if P else S.zeros(0,4)
    d = smith_normal_form(R,domain=S.ZZ)
    assert all(abs(d[i,i]) in (0,1,2) for i in range(min(d.shape)))
    ns = R.nullspace()
    V = S.Matrix.hstack(*ns) if ns else S.zeros(4,0)
    return R, simple, V, list(V.T.rref()[1])

def diagram(simple,u):
    f = u
    for _ in range(13):
        imgs = [tuple(S.Matrix([a])*f) for a in simple]
        if all(v in simple for v in imgs):
            return tuple(sorted(map(len,cycles([simple.index(v) for v in imgs]))))
        # Left-reflect a simple root with negative image, decreasing Coxeter length.
        a = next(a for a,v in zip(simple,imgs) if v!=pos(v))
        f = refl[a]*f
    raise AssertionError("chamber reduction")

series = defaultdict(lambda:[S.S.Zero,S.S.Zero])
for u,h in reps:
    orbits = cycles([roots.index(pos(S.Matrix([a])*u)) for a in roots])
    n = u.charpoly(q).as_expr()
    counts, keys = [], []
    for mask in range(1<<len(orbits)):
        sub = tuple(sorted(j for i,c in enumerate(orbits) if mask>>i&1 for j in c))
        R,sim,V,piv = rootdata(sub)
        conn = (V[piv,:].inv()*(u*V)[piv,:]).charpoly(q).as_expr() if piv else S.S.One
        index = abs(hermite_normal_form((3*u-I).col_join(R).T).det())
        z = S.expand(conn * S.Rational(index,conn.subs(q,3)))
        counts.append(z)
        keys.append((sub,z))
    for i in range(len(orbits)):
        for mask in range(len(counts)):
            if not (mask>>i)&1:
                counts[mask] = S.expand(counts[mask]-counts[mask|(1<<i)])
    for cnt,(sub,z) in zip(counts,keys):
        if cnt!=0:
            s = series[len(sub),z,diagram(rootdata(sub)[1],u)]
            s[0] += cnt/h
            s[1] += cnt/(h*n)

print("Each semisimple series: positive root count, diagram cycle lengths, rational center, multiplicity, centralizer order")
full = 0
for (r,z,cy),(m,mass) in sorted(series.items(),key=lambda x:(x[0][0],str(x[0][1]),x[0][2])):
    m = S.factor(m)
    c = S.factor(m*q**(2*r)/mass)
    assert S.denom(c)==1
    print(r,cy,S.factor(z),m,c,sep=" | ")
    full += m*q**(2*r)/c
assert S.cancel(full)==1
print("Normalized Jordan-series total:",S.cancel(full))

M = q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1)
P,N = q**2+q+1,q**2-q+1
unip = [M,q**12*(q**6-1),q**10*(q**2-1),2*q**8*P,2*q**8*N,q**6,q**4]
print("Pure unipotent class-size sum minus q^24:",S.factor(sum(M/c for c in unip)-q**24))
assert S.cancel(sum(M/c for c in unip)-q**24)==0

odd = [(m,z) for (r,z,cy),(m,_) in series.items() if not r and z.subs(q,3)%2]
odd += [(m,z*q**2) for (r,z,cy),(m,_) in series.items() if r==3 and z.subs(q,3)%2 and len(cy)<=2 and sum(cy)==2]
odd += [(1,q**6),(1,q**4)]
delta = S.factor(sum(m/c for m,c in odd))
print("Candidate complete odd-centralizer rows (multiplicity, centralizer):",
      [(S.factor(m),S.factor(c)) for m,c in odd])
print("delta =",delta)
for k in (3,5,7,9,11):
    x = delta.subs(q,k)
    print("q, delta, D, |G|, gap:",k,x,x*M.subs(q,k),M.subs(q,k),x-S.Rational(89,325))
num,den = S.fraction(S.factor(delta-S.Rational(89,325)))
print("gap denominator:",S.factor(den))
print("shifted numerator, ascending:",S.Poly(num.subs(q,q+3),q).all_coeffs()[::-1])
print("derivative sign (numerator coefficients at q=x+3):")
a,b = S.fraction(S.factor(S.diff(delta,q)))
print(S.factor(b),S.Poly(a.subs(q,q+3),q).all_coeffs()[::-1])
```
