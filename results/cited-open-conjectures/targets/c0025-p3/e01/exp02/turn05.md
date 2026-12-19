```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd, prod
import numpy as np
import sympy as s
from sympy.matrices.normalforms import smith_normal_form

I = np.eye(4, dtype=np.int64)
C = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(C[:,i], I[i]) for i in range(4)]
F = np.diag([4,4,2,2]) @ I[::-1]
W, idx = [I], {I.tobytes():0}
for w in W:
    for r in S:
        v = w @ r
        if v.tobytes() not in idx:
            idx[v.tobytes()] = len(W)
            W.append(v)
Wa = np.array(W)
refs = Wa[[w.trace()==2 and np.array_equal(w@w,I) for w in W]]

def torus(w):
    H = s.Matrix(w@F-I)
    d = abs(int(H.det()))
    invs = [abs(int(x)) for x in smith_normal_form(H,domain=s.ZZ).diagonal()]
    assert prod(invs)==d
    gen = np.array(H.adjugate().T.tolist(),dtype=np.int64)
    o = (0,0,0,0)
    pts, todo = {o}, deque([o])
    while todo:
        v = todo.popleft()
        for g in gen:
            z = tuple(map(int,(v+g)%d))
            if z not in pts:
                pts.add(z)
                todo.append(z)
    assert len(pts)==d
    freqs = Counter()
    for v in pts:
        h = gcd(d,*v)
        n = d//h
        orb = (Wa@(np.array(v)//h))%n
        best = orb[np.lexsort(orb[:,::-1].T)[0]]
        freqs[n,*map(int,best)] += 1
    return d,invs,freqs

levi = set(torus(I)[2]) | set(torus(S[0])[2])
mass = defaultdict(Fraction)
todo = set(range(len(W)))
while todo:
    j = min(todo)
    orbit, queue = {j}, deque([j])
    while queue:
        v = W[queue.popleft()]
        for i in range(4):
            k = idx[(S[i]@v@S[3-i]).tobytes()]
            if k not in orbit:
                orbit.add(k)
                queue.append(k)
    todo -= orbit
    d,invs,freqs = torus(W[j])
    # At 8, test whether the Levi criterion reduces to an order test,
    # including for nonregular elements and for the torus of order 81.
    assert all((k in levi)==(63%k[0]==0) for k in freqs)
    assert sum(v for k,v in freqs.items() if k in levi)==prod(gcd(i,63) for i in invs)
    for k,v in freqs.items():
        mass[k] += Fraction(v*len(orbit),1152*d)

q = 8
G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
Sz = q**2*(q**2+1)*(q-1)
rows = Counter()
for k,mu in mass.items():
    if k in levi: continue
    n,v = k[0],np.array(k[1:])
    N = int(np.all((refs@v-v)%n==0,axis=1).sum())
    c = Fraction(q**N,mu)
    assert c.denominator==1 and N in (0,4)
    c = int(c)
    rows[n,c] += 1
    if N==4:
        t,rem = divmod(c,Sz)
        assert not rem and t in (5,13)
        rows[2*n,t*q**2] += 1
        rows[4*n,t*2*q] += 2

print("q=8 zero classes by (element order, centralizer order, multiplicity):")
for (n,c),M in sorted(rows.items()):
    print(n,c,M)
assert sum(rows.values())==53
D8 = sum(Fraction(M,c) for (n,c),M in rows.items())
assert D8 == sum(mu for k,mu in mass.items() if k not in levi)
print("zero sum, derangement count, excess:",D8,D8*G,D8-Fraction(89,325))

# Rewrite the generic torus count as a sum of individually increasing
# fractions. This gives a sign certificate without a large derivative.
u,x = s.symbols("u x",positive=True)
Q = 2*u**2
terms = []
for e in (-1,1):
    t = Q+1+e*2*u
    l = Q**2+Q+1+e*2*u*(Q+1)
    terms += [(144,1-1/t),(96,1-1/l),(12,1-1/t**2)]
h = Q**2-Q+1
terms += [(192,1-3/h),(72,1-1/(Q**2+1)),
          (24,(Q-8)*(Q-2)/(Q+1)**2)]
for _,f in terms:
    n,d = s.fraction(s.factor(s.diff(f,u)))
    for p in (n,d):
        a = s.Poly(p.subs(u,x+2),x).all_coeffs()
        assert min(a)>=0 and a[-1]>0
D = s.factor(sum(w*f for w,f in terms)/1152)
assert D.subs(u,2)==s.Rational(D8.numerator,D8.denominator)
print("strictly increasing for u>=2; minimum, limit:",D.subs(u,2),s.limit(D,u,s.oo))
```
