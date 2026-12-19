```python
import itertools as it
import math
from collections import Counter
import sympy as sp

# Audit the geometric implication of the last SAT test. Work in coordinates
# (d,A,B,C) over Z_(2), with core planes A_i=(p mod 2)d for 2<=p<=7.
# Test incidences both over Q and in the actual characteristic-two fiber.
def pts(m):
    return [p for p in range(8) if m >> p & 1]

E = [m for m in range(256) if m.bit_count() == 2]
H = [m for m in range(256) if m.bit_count() == 4 and
     not __import__("functools").reduce(int.__xor__, pts(m))]
core = 252
L = [e for e in E if e & core == e]
J = [h for h in H if (h & core).bit_count() >= 3]
gs = [12, 48, 192]
lost = [e for e in E if e not in L]
bad = [g + 3 for g in gs]
assert set(H) == set(J + bad)

def r2(X):
    piv = {}
    for w in X:
        n = sum((x % 2) << j for j, x in enumerate(w))
        while n:
            j = n.bit_length() - 1
            if j not in piv:
                piv[j] = n
                break
            n ^= piv[j]
    return len(piv)

from functools import lru_cache
@lru_cache(None)
def rq(X):
    return sp.Matrix(X).rank()

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

forms = [(0,1,1,1), (1,1,1,1)]
forms += [tuple([-(p % 2)] + [int(j == p//2-1) for j in range(3)])
          for p in range(2,8)]
point = {}
for h in H:
    vv = [z for z in it.product(range(2),repeat=4) if any(z)
          and all((dot(forms[p],z) % 2 == 0) == bool(h >> p & 1) for p in range(8))]
    assert len(vv) == 1
    point[h] = vv[0]
line = {e:tuple(point[h] for h in H if h&e == e) for e in E}
assert all(r2(t) == 2 for t in line.values())
assert all(set(h for h in H if r2(line[e]+(point[h],)) == 2) ==
           set(h for h in H if h&e == e) for e in E)

# The eleven core point centers are eight unit-cube corners and three
# coordinate points at infinity. Every core line lifts as their span.
coreline = {e:tuple(point[h] for h in J if h&e == e) for e in L}
for e in L:
    assert rq(coreline[e]) == 2
    assert all((rq(coreline[e]+(point[h],)) == 2) == (e&h == e) for h in J)

# On X_core, two lost lines meeting originally at an old point are
# separated by its point blowup. At a bad point the core line g was
# blown up: two directions meet on its fiber iff their planes with g
# agree, i.e. iff their spans with g have rank three.
meet = set()
for e,f in it.combinations(lost,2):
    if r2(line[e]+line[f]) == 4:
        continue
    common = [h for h in H if h&e == e and h&f == f]
    assert len(common) == 1
    h, = common
    if h in J:
        continue
    g = h & core
    if r2(line[e]+line[f]+line[g]) == 3:
        meet.add(tuple(sorted((e,f))))
expected = {tuple(sorted(((1<<p)+1,(1<<p)+2))) for p in range(2,8)}
assert meet == expected
assert all(r2(line[e]+line[g]) == (3 if e == 3 or (e&g) else 4)
           for e in lost for g in gs)
# The meeting partners are distinct straight lines in the SAME plane
# containing g. Blowing up g restricts to the identity on that plane.
# They still meet simply; its tangent plane is transverse to the fiber.
# Blowing up that fiber therefore separates the two partners.
print("special-fiber intersecting lost pairs after all core blowups:",sorted(meet))

def sidepoints(o):
    t = [(-1)**s for s in o]
    return [(0,0,1,t[0]),(0,1,0,t[1]),(0,1,t[2],0)]

diag = {}
for p in range(2,8):
    for s in (0,1):
        e = (1<<p)+(1<<s)
        diag[e] = tuple(point[h] for h in J if h&e == e)
        assert len(diag[e]) == rq(diag[e]) == 2
        assert all((rq(diag[e]+(point[h],)) == 2) == (e&h == e) for h in J)
collinear = []
checks = Counter()
for o in it.product(range(2),repeat=3):
    W = sidepoints(o)
    for j,g in enumerate(gs):
        w = W[j]
        assert rq(coreline[g]+(w,)) == 2
        assert tuple(x % 2 for x in w) == point[g+3]
        for p in pts(g):
            for s in (0,1):
                e = (1<<p)+(1<<s)
                incident = rq(diag[e]+(w,)) == 2
                assert incident == (((p&1)^s) == o[j])
                checks["oriented fiber/diagonal incidences"] += 1
    if rq(tuple(W)) == 2:
        collinear.append(o)
        assert r2(tuple(W)) == 2 and r2(tuple(W)+line[3]) == 2
        assert all(rq(tuple(W)+(point[h],)) == 3 for h in J)
assert collinear == [(0,0,1),(0,1,0),(1,0,0),(1,1,1)]
print("integral lift, including 01 when required:",collinear,dict(checks))

# Audit all local degree implications used in turn 18. Values >=2 for
# a diagonal degree are interchangeable; reserve >=5 is interchangeable
# with 5, since at most five retained lines meet an omitted fiber.
local = Counter()
for dg,bg,b01,keep01 in it.product(range(2),range(6),range(2),range(2)):
    if keep01>b01 or b01>dg:
        continue
    for ds in it.product((-1,0,1,2),repeat=4):
        if any(ds[j]+ds[j+1]<0 for j in (0,2)):
            continue
        for bs in it.product(range(2),repeat=4):
            if any(b>dg or d+2*b-dg<0 for b,d in zip(bs,ds)):
                continue
            for take in (False,True):
                for sign in ((0,1) if take else (0,)):
                    ret = [d-int(take)<0 for d in ds]
                    if take:
                        if dg!=1 or any(ret[j] and ((j//2)^(j%2))!=sign for j in range(4)):
                            continue
                    elif bg<sum(ret)+keep01:
                        continue
                    assert all(not t or b==1 for t,b in zip(ret,bs))
                    if not take:
                        assert not(ret[0] and ret[1]) and not(ret[2] and ret[3])
                        assert not(any(ret) or keep01) or dg==1
                        assert bg-sum(ret)-keep01>=0
                    for j in range(4):
                        if not ret[j]:
                            newdeg = ds[j]-int(take)-int(not take and ret[j^1])
                            assert newdeg>=0
                    local["taken fiber" if take else "omitted fiber"] += 1
print("compatible local degree-state checks:",dict(local))

# At an omitted fiber meeting a retained line, use coordinates with
# ideals C=(r,t), R=(s,t). Check I_C O * I_(strict R) <= I_R O on both
# charts of Bl_C; one copy of the omitted fiber suffices (d_g=1).
# The retained lines are disjoint, so the containment is needed for
# only one line at any given point, even when several meet the fiber.
def contained(gens, target):
    return all(any(all(v<=u for v,u in zip(t,g)) for t in target) for g in gens)
assert contained([(1,1,0),(1,0,1)],[(0,1,0),(1,0,1)])  # r chart: t=r*t'
assert contained([(0,0,1)],[(0,1,0),(0,0,1)])          # t chart: r=t*r'
print("both ideal-containment charts verified")

# Sharp actual orbit-4 inputs in the stipulated gap. Independent degree
# and K checks via the graph of the two skew-line pencils. In
# P^3 x P^1 x P^1 this graph is the complete intersection of classes
# H+U, H+V. It is the blowup of the two disjoint base lines. W maps
# to it; the two generators pull back U,V. The Koszul resolution
# computes inverse chi independently of the rank-four score formula.
e,f = 40,192
assert not any(h&e==e and h&f==f for h in H) and not(e&f)
fl = [0]+[1<<p for p in range(8)]+E+H+[255]
hh,uu,vv = sp.symbols("H U V")
def C2(t): return t*(t-1)//2
def C3(t): return t*(t-1)*(t-2)//6
for k in (0,1,2):
    x=y=5
    summands=[(e,x),(f,y),(255,k)]
    ht={m:sum(n for T,n in summands if T&m==T) for m in fl}
    a=ht[255]
    intervals=0
    for bot in fl:
        for top in fl:
            if bot==top or bot&top!=bot:
                continue
            mass=[0]*8
            for T,n in summands:
                if T&top==T and T&bot!=T:
                    mass[pts(T & ~bot)[0]]+=n
            assert sum(mass)==ht[top]-ht[bot]
            for m in fl:
                if bot&m==bot and m&top==m:
                    assert sum(mass[p] for p in pts(m^bot))>=ht[m]-ht[bot]
            intervals+=1
    assert intervals==297 and max(ht[h] for h in H)<=a-3
    dd={t:a+2*ht[t]-sum(ht[h] for h in H if h&t==t) for t in E}
    vol=a**3-sum(ht[h]**3 for h in H)+sum(2*ht[t]**3-3*dd[t]*ht[t]**2 for t in E)
    P=C3(a-1)-sum(C3(ht[h]) for h in H)+sum(
        (1-dd[t])*C2(ht[t])+2*C3(ht[t]) for t in E)
    independentV=int(sp.Poly((hh+uu)*(hh+vv)*(k*hh+x*uu+y*vv)**3,
                             hh,uu,vv).coeff_monomial(hh**3*uu*vv))
    chi=sum((-1)**(i+j)*C3(3-k-i-j)*(1-x-i)*(1-y-j)
            for i,j in it.product(range(2),repeat=2))
    assert (vol,P)==(independentV,-chi)
    print("5Y_40+5Y_192+k alpha:",k,"a,max plane:",a,max(ht[h] for h in H),
          "intervals",intervals,"(V,P)",(vol,P))
```
