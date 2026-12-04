```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from math import factorial, gcd, lcm, comb
import numpy as np
from scipy.optimize import linprog

# Take the first monic degree-five divisor of Phi_11 over F_3.
for f in product(range(3), repeat=5):
    rem = [1]*11
    for j in range(10, 4, -1):
        for i, c in enumerate((*f, 1)):
            rem[j-5+i] = (rem[j-5+i] - rem[j]*c) % 3
    if not any(rem):
        break
else:
    raise AssertionError("no factor")
v = (1,0,0,0,0)
cols = []
for _ in range(11):
    cols.append(v)
    v = tuple(((v[i-1] if i else 0)-v[4]*f[i]) % 3 for i in range(5))
assert v == cols[0] and len(set(cols)) == 11

E = 2047
def bits(m):
    return [i for i in range(11) if m >> i & 1]
def rank(m):
    basis = {}
    for i in bits(m):
        w = list(cols[i])
        for j in range(5):
            if w[j]:
                if j not in basis:
                    basis[j] = [(x*w[j]) % 3 for x in w]
                    break
                t = w[j]
                w = [(x-t*y) % 3 for x,y in zip(w,basis[j])]
    return len(basis)
rk = list(map(rank,range(E+1)))
fl = [m for m in range(E+1) if all(rk[m|1<<i] > rk[m] for i in bits(E^m))]
by = [[m for m in fl if rk[m]==j] for j in range(6)]
assert list(map(len,by)) == [1,11,55,165,66,1]
assert all(m.bit_count()==5 for m in by[4])
signs = np.array([(1,*s) for s in product((1,-1),repeat=4)])
golay = set()
for I in combinations(range(11),5):
    n = np.count_nonzero(np.all(signs @ np.array([cols[i] for i in I]) % 3 == 0,axis=1))
    assert n in (0,1)
    if n:
        golay.add(sum(1<<i for i in I))
assert golay == set(by[4])

grp = [{m:sum(1<<((k*i+t)%11) for i in bits(m)) for m in fl}
       for k in (1,3,9,5,4) for t in range(11)]
orbs = []
for lev in (2,3,4):
    pool = set(by[lev])
    part = []
    while pool:
        s = min(pool)
        O = {g[s] for g in grp}
        assert O <= pool
        pool -= O
        part.append(sorted(O))
    orbs += sorted(part,key=lambda O:(len(O),O[0]))
assert list(map(len,orbs)) == [55,55,55,55,11,55]
typ = {m:j for j,O in enumerate(orbs) for m in O}
unit = np.eye(7,dtype=np.int64)
zero = np.zeros(7,dtype=np.int64)
u = {m:(unit[6] if m==E else unit[typ[m]] if m in typ else zero) for m in fl}
print("field coefficients, constant first:", (*f,1))
print("orbit representatives:", [bits(O[0]) for O in orbs])

def below(x,y):
    return x&y == x
def hist(ms):
    return tuple(Counter(typ[m] for m in ms)[j] for j in range(6))
trip = [hist(h for h in by[4] if below(orbs[j][0],h)) for j in (1,2,3)]
p = orbs[0][0]
T = [s for s in by[3] if below(p,s)]
tc = hist(T)
hc = Counter((typ[h],hist(s for s in T if below(s,h))) for h in by[4] if below(p,h))
assert len(T)==9 and sum(hc.values())==12
print("triple-to-pentad counts:", [v[4:] for v in trip])
print("pair triple counts:",tc[1:4],"pair pentad types:",
      [(j,c[1:4],n) for (j,c),n in sorted(hc.items())])

def C(x,k):
    y = 1
    for i in range(k):
        y = y*(x-i)
    return y//factorial(k)

# Successive blowups of P^4 at points, strict lines, strict planes.
# On a center the normal bundle is a sum of copies of one line bundle.
# On a line its degree is -3. On a plane its class is -8H+2 sum e.
def evaluate(R,a,vol=False):
    x = R.T
    def dot(c):
        return sum(n*x[j] for j,n in enumerate(c) if n)
    if vol:
        res = a**4 - sum(len(orbs[j])*x[j]**4 for j in (4,5))
    else:
        res = C(a-1,4) - sum(len(orbs[j])*C(x[j],4) for j in (4,5))
    for j,ct in enumerate(trip,1):
        c, d = x[j], a-dot(ct)
        if vol:
            res -= 55*(4*c**3*d+9*c**4)
        else:
            res += 55*((1-d)*C(c,3)-9*C(c+1,4))
    z, d = x[0], a-dot(tc)
    ms = [(n,x[j]-dot(c)) for (j,c),n in hc.items()]
    if vol:
        res -= 55*(6*z*z*(d*d-sum(n*m*m for n,m in ms))
                   +8*z**3*(8*d-2*sum(n*m for n,m in ms))+48*z**4)
    else:
        for t in range(2,int(z.max())+1):
            chi = C(2-d-8*t,2)-sum(n*C(m+2*t,2) for n,m in ms)
            res -= 55*(z>=t)*(t-1)*chi
    return res

probe = np.array([[0,0,0,0,0,0],[1,3,1,0,2,4],[4,2,6,3,7,9]], dtype=np.int64)
assert np.array_equal(evaluate(probe,19,True),
    sum((-1)**k*comb(4,k)*evaluate(k*probe,19*k) for k in range(5)))
assert evaluate(probe[:1],1)[0]==0 and evaluate(probe[:1],1,True)[0]==1

# Necessity and sufficiency on an interval reduce to masses on its atoms:
# each intermediate flat is a union of atoms after removing the lower endpoint.
# On rank-gap-two intervals the atoms partition B\P, giving a single cut.
seen, cuts, intervals = set(), set(), []
for P in fl:
    for B in fl:
        gap = rk[B]-rk[P]
        if gap<2 or not below(P,B) or (P,B) in seen:
            continue
        seen.update((g[P],g[B]) for g in grp)
        gs = [G for G in fl if G!=P and G!=B and below(P,G) and below(G,B)]
        atoms = [G for G in gs if rk[G]==rk[P]+1]
        tot = u[B]-u[P]
        rhs = np.array([u[G]-u[P] for G in gs])
        if gap==2:
            cuts.add(tuple(tot-rhs.sum(axis=0)))
        elif (P,B)!=(0,E):  # Global uniform masses a/11 checked by the box.
            A = np.array([[int(below(h,G)) for h in atoms] for G in gs], dtype=int)
            intervals.append((P,B,A,rhs,tot))
intervals.sort(key=lambda iv: iv[2].size)
basecuts = sorted(cuts)
extra = []
print("rank-gap-two cuts, remaining interval orbits:",len(basecuts),len(intervals))

def separate(row):
    # Floating LP only proposes rational certificates. Every decision is exact.
    for P,B,A,U,S in intervals:
        b, budget = U@row, int(S@row)
        lp = linprog(np.ones(A.shape[1]),A_ub=-A,b_ub=-b,
                     bounds=(None,None),method="highs-ds")
        assert lp.success,(P,B,lp.message)
        w = [Fraction(float(x)).limit_denominator(100000) for x in lp.x]
        if sum(w)<=budget and all(sum(w[i] for i in np.flatnonzero(ar))>=int(v)
                                  for ar,v in zip(A,b)):
            continue
        y = [Fraction(float(-x)).limit_denominator(100000) for x in lp.ineqlin.marginals]
        assert min(y)>=0 and all(sum(y[i] for i in np.flatnonzero(col))==1 for col in A.T)
        den = lcm(*(v.denominator for v in y))
        cut = den*S - np.array([int(v*den) for v in y],dtype=np.int64)@U
        cut //= gcd(*(abs(int(v)) for v in cut))
        assert cut@row<0,(P,B,row,w,y)
        return cut
    return None

totals = np.zeros(6,dtype=np.int64)
best = (0,1,(0,)*6,1)  # alpha; zero masses except one unit if B=E
print("a : box, Q<0, also V>0, also rank-gap-two, LP-tested, certified negative")
for a in range(1,23):
    caps = [a*s//11 for s in (2,3,3,3,5,5)]
    R = np.indices(tuple(n+1 for n in caps),dtype=np.int64).reshape(6,-1).T
    box = len(R)
    q = evaluate(R,a)
    R = R[q<0]
    neg = len(R)
    if neg:
        R = R[evaluate(R,a,True)>0]
    big = len(R)
    Y = np.column_stack((R,np.full(len(R),a,dtype=np.int64)))
    for cut in basecuts:
        Y = Y[Y@cut>=0]
    coarse = len(Y)
    for cut in extra:
        Y = Y[Y@cut>=0]
    tested = cert = 0
    while len(Y):
        row = Y[0]
        tested += 1
        cut = separate(row)
        if cut is not None:
            extra.append(cut)
            Y = Y[Y@cut>=0]
        else:
            cert += 1
            X = row[None,:6]
            candidate = (int(evaluate(X,a)[0]),a,tuple(map(int,row[:6])),
                         int(evaluate(X,a,True)[0]))
            if candidate<best:
                best = candidate
                print("new minimum:",best,flush=True)
            Y = Y[1:]
    counts = (box,neg,big,coarse,tested,cert)
    totals += counts
    print(a,counts,flush=True)
print("totals:",totals.tolist(),"extra certified cuts:",len(extra))
print("minimum (Q,a,heights,V):",best)
```
