```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd
import numpy as np
import sympy as sp

x = sp.symbols("x", positive=True)
a, b = 2*x**2, 4*x**4
p = a*b
chambers = (1+a)*(1+b)*(1+p+p**2+p**3)

# Principal-series degrees from the symmetrizing trace of H(I_2(8)).
# Keep exactly the rows on which (1+T_s)/(1+a) has rank one.
degrees = {"trivial": sp.Integer(1)}
def schur_degree(even, odd_s, odd_t, dim):
    norm = even[0]**2 + even[4]**2/p**4
    norm += sum(2*even[i]**2/p**i for i in range(1,4))
    norm += sum((odd_s[i]**2/a + odd_t[i]**2/b)/p**i for i in range(4))
    return sp.factor(dim*chambers/norm)

degrees["s+,t-"] = schur_degree(
    [(-a)**i for i in range(5)],
    [a*(-a)**i for i in range(4)],
    [-(-a)**i for i in range(4)], 1)
for k,c in enumerate([4*x**3, sp.Integer(0), -4*x**3], 1):
    def traces(v0, v1, n):
        v = [v0,v1]
        while len(v)<n:
            v.append(sp.expand(c*v[-1]-p*v[-2]))
        return v
    E = traces(2,c,5)
    O_s = traces(a-1,(a-1)*c+a*(b-1),4)
    O_t = traces(b-1,(b-1)*c+b*(a-1),4)
    degrees[f"rho_{k}"] = schur_degree(E,O_s,O_t,2)
assert sp.factor(sum(degrees.values())-(a*a+1)*(a**3+1)*(a**6+1))==0
print("five principal-series rows (label, generic degree, degree at q=8)")
for label,d in degrees.items():
    print(label,d,d.subs(x,2))

q = 8
I = np.eye(4,dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]],dtype=np.int64)
S = [I-np.outer(A[:,i],I[i]) for i in range(4)]
F = np.diag([4,4,2,2]) @ I[::-1]
W, idx = [I], {I.tobytes():0}
for w in W:
    for s in S:
        h = w@s
        if h.tobytes() not in idx:
            idx[h.tobytes()] = len(W)
            W.append(h)
Wa = np.stack(W)
roots = np.unique(Wa.reshape(-1,4),axis=0)
assert len(roots)==48 and len(W)==1152
seen, reps, z = {}, [], []
for k in range(len(W)):
    if k in seen:
        continue
    j = len(reps)
    reps.append(k)
    seen[k], todo, size = j,[k],0
    while todo:
        h = todo.pop()
        size += 1
        for i in range(4):
            t = idx[(S[i]@W[h]@S[3-i]).tobytes()]
            if t not in seen:
                seen[t] = j
                todo.append(t)
    z.append(len(W)//size)
lev = {seen[0],seen[idx[S[0].tobytes()]]}
incid, torord = defaultdict(Counter), []
for j,k in enumerate(reps):
    B = sp.Matrix(W[k]@F-I)
    d = abs(int(B.det()))
    generators = np.array(B.adjugate(),dtype=np.int64).T % d
    pts, todo = {(0,)*4},deque([(0,)*4])
    while todo:
        v = todo.popleft()
        for g in generators:
            u = tuple(map(int,(v+g)%d))
            if u not in pts:
                pts.add(u)
                todo.append(u)
    assert len(pts)==d
    torord.append(d)
    for v in pts:
        g = gcd(d,*v)
        n = d//g
        rep = min(map(tuple,((Wa @ (np.array(v)//g)) % n).tolist()))
        incid[n,rep][j] += 1
assert len(incid)==64

rows = Counter()
for (n,v),cnt in incid.items():
    if set(cnt)&lev:
        continue
    packet = sum(Fraction(c,z[j]*torord[j]) for j,c in cnt.items())
    annihilated = roots[(roots@v)%n==0]
    if not len(annihilated):
        j, = cnt
        assert packet==Fraction(1,torord[j])
        rows[n,"torus",1,torord[j]] += 1
        continue
    assert len(annihilated)==8 and sp.Matrix(annihilated).rank()==2
    # The rank-two, eight-root subsystem is B2, with Ree Frobenius
    # interchanging root lengths. Its finite derived group is Sz(q).
    sz = q**2*(q**2+1)*(q-1)
    centralizer = q**4 / packet
    h = centralizer/sz
    assert h.denominator==1 and h==n
    # Sz(q): one involution class, two order-four classes.
    subrows = [(1,sz,1),(2,q*q,1),(4,2*q,2)]
    assert sum(Fraction(m,int(h)*c) for _,c,m in subrows)==packet
    for u,c,m in subrows:
        rows[n,"Sz x center",u,int(h)*c] += m

print("ALL zero rows: |s|, C(s) type, |u|, |C(su)|, number of classes, mass")
delta = Fraction()
for (n,typ,u,c),m in sorted(rows.items()):
    print(n,typ,u,c,m,Fraction(m,c))
    delta += Fraction(m,c)
G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
assert (G*delta).denominator==1 and delta==Fraction(200343287,323749075)
print("zero class count, #derangements, |G|, delta:",sum(rows.values()),G*delta,G,delta)
```
