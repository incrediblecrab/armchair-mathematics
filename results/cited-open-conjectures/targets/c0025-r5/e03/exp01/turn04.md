```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import chain
from math import gcd, lcm
import numpy as np
from sympy import Matrix

C = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
I = np.eye(4,dtype=np.int64)
S = []
for i in range(4):
    s = I.copy()
    s[i] -= C[i]
    S.append(s)

def closure(gens):
    todo = [I]
    seen = {I.tobytes()}
    for a in todo:
        for s in gens:
            b = a @ s
            k = b.tobytes()
            if k not in seen:
                seen.add(k)
                todo.append(b)
    return todo

W = closure(S)
assert len(W)==1152
wall = np.stack(W)
inv = {w.tobytes():np.array(Matrix(w).inv().tolist(),dtype=np.int64) for w in W}
def key(v):
    return tuple(map(int,v))

def tori(F):
    remaining = {(w@F).tobytes():w@F for w in W}
    types, itype = [], {}
    while remaining:
        y = remaining.pop(next(iter(remaining)))
        todo = [y]
        for a in todo:
            itype[a.tobytes()] = len(types)
            for s in S:
                k = (s@a@s).tobytes()
                if k in remaining:
                    todo.append(remaining.pop(k))
        A = Matrix(y-I)
        d = abs(int(A.det()))
        gens = np.array((A.inv()*d).tolist(),dtype=np.int64).T
        types.append((y,len(todo),d,gens))
    N = lcm(*(d for _,_,d,_ in types))
    cache, twist = {}, {}
    mass = Counter()
    supp, actual = [], []
    def can(v):
        return cache[key(v%N)]
    for y,m,d,gens in types:
        todo,seen = [(0,)*4],{(0,)*4}
        for v in todo:
            for g in gens:
                z = key((v+g)%d)
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        assert len(todo)==d
        elts = [np.array(v)*(N//d) for v in todo]
        actual.append(elts)
        classes = set()
        for v in elts:
            if key(v) not in cache:
                orb = list(map(tuple,(wall@v%N).tolist()))
                a = min(orb)
                u = W[orb.index(a)]
                cache.update(dict.fromkeys(orb,a))
                twist[a] = u@y@inv[u.tobytes()]
            a = can(v)
            classes.add(a)
            mass[a] += Q(m,len(W)*d)
        supp.append(classes)
    def order(k):
        return N//reduce(gcd,k,N)
    def meets(ws):
        return set(chain.from_iterable(supp[i] for i in
                   {itype[(w@F).tobytes()] for w in ws}))
    assert sum(mass.values())==1
    return N,can,mass,order,meets,twist,types,actual

G = 2**24 * 3 * 63 * 255 * 4095
N,can,mass,order,meets,twist,types,actual = tori(2*I)
target = Q(89,325)
def lower(title,bad):
    bad = set(bad)
    lo = sum((mass[k] for k in bad),Q(0))
    D = G*lo
    assert D.denominator==1
    print(title,"forced semisimple parts (order,mass):",
          sorted((order(k),str(mass[k])) for k in bad),
          "delta >=",lo,"integer margin >=",325*D-89*G,flush=True)
    return lo

for primes,title in [
    ((5,17),"includes 3D4(2):3 and (L3(2) x L3(2)):2"),
    ((7,17),"includes the full Ree subgroup 2F4(2) and L4(3):2"),
    ((7,13),"includes any 17-local subgroup lacking 7 and 13"),
    ((5,7),"no 5 or 7")]:
    lower("F4(2), no primes "+str(primes)+"; "+title,
          [k for k in mass if any(order(k)%p==0 for p in primes)])

# A cyclic Sylow 7 of order 7 gives only one conjugacy class of
# order-seven subgroups, even if its generators are not all conjugate.
buckets = Counter()
for k,m in mass.items():
    o = order(k)
    if o%7==0:
        v = (o//7)*np.array(k)
        cyc = min(can(j*v) for j in range(1,7))
        buckets[cyc] += m
lo = sum(m for k,m in mass.items() if order(k) in (13,17))
lo += sum(buckets.values()) - max(buckets.values())
print("F4(2) order-7 cyclic-subgroup buckets:",sorted(map(str,buckets.values())),
      "no 13,17 and |H|_7=7: delta >=",lo,
      "integer margin >=",325*G*lo-89*G,flush=True)

# Generate both D4 subsystems as the two conjugacy classes of root
# reflections. For N(D4)/D4 = S3 an odd-order s must have s^3 in D4.
rootdata = {}
for i in (0,2):
    todo = [(C[i],S[i])]
    seen = {key(C[i])}
    for a,r in todo:
        for s in S:
            b = a@s
            if key(b) not in seen:
                seen.add(key(b))
                todo.append((b,s@r@s))
    rootdata.update({key(a):r for a,r in todo})
    D4 = closure(list({r.tobytes():r for _,r in todo}.values()))
    assert len(D4)==192
    inside = meets(D4)
    lower("F4(2)/N(split D4), reflection orbit of node "+str(i),
          [k for k in mass if can(3*np.array(k)) not in inside])
assert len(rootdata)==48

# Determine the rational root factors of the nonidentity semisimple
# centralizers, for subsequent ordinary-class matching if needed.
rho = np.array((Matrix(C).inv()*Matrix([1]*4)).tolist(),dtype=np.int64).ravel()
descriptions = Counter()
for k,m in mass.items():
    if order(k)==1:
        continue
    pos = {a for a in rootdata if np.dot(a,rho)>0 and np.dot(a,k)%N==0}
    base = sorted(a for a in pos if not any(key(np.subtract(a,b)) in pos for b in pos))
    rs = [rootdata[a] for a in base]
    w = twist[k]//2
    for u in closure(rs):
        perm = [key(a@u@w) for a in map(np.array,base)]
        if set(perm)==set(base):
            break
    else:
        raise ArithmeticError("no stable positive system")
    p = [base.index(a) for a in perm]
    comps = []
    left = set(range(len(base)))
    while left:
        a = min(left)
        left.remove(a)
        part = [a]
        for b in part:
            for d in list(left):
                if not np.array_equal(rs[b]@rs[d],rs[d]@rs[b]):
                    left.remove(d)
                    part.append(d)
        comps.append(tuple(sorted(part)))
    factors = []
    left = set(comps)
    while left:
        comp = min(left)
        a = comp
        length = 0
        while a in left:
            left.remove(a)
            length += 1
            a = tuple(sorted(p[j] for j in a))
        assert a==comp
        diagram = list(comp)
        for _ in range(length):
            diagram = [p[j] for j in diagram]
        bonds = []
        for i,b in enumerate(comp):
            for d in comp[:i]:
                t = rs[b]@rs[d]
                z = I.copy()
                for e in range(1,7):
                    z = z@t
                    if np.array_equal(z,I):
                        break
                if e>2:
                    bonds.append(e)
        factors.append((len(comp),tuple(sorted(bonds)),2**length,diagram!=list(comp)))
    descriptions[order(k),m.numerator*m.denominator,tuple(sorted(factors))] += 1
print("F4(2) nonidentity semisimple centralizers:",
      "(order, |C|, ((rank,bond orders,field size,twisted),...)): multiplicity",
      sorted(descriptions.items()),flush=True)

# Independent zero control. Work first in the FULL Ree group, using its
# exceptional isogeny on cocharacters. No derangement count is supplied.
R = I[:,::-1] @ np.diag([1,1,2,2])
assert np.array_equal(R@R,2*I)
assert all(np.array_equal(R@S[i],S[3-i]@R) for i in range(4))
N,can,mass,order,meets,twist,types,actual = tori(R)
full = 2**12 * 65 * 15 * 9
simple = full//2
for J in ([0,3],[1,2]):
    missing = set(mass)-meets(closure([S[i] for i in J]))
    print("Full Ree parabolic Levi nodes",J,"missing semisimple parts",
          sorted((order(k),str(mass[k])) for k in missing),flush=True)
    if {order(k) for k in missing}=={5,13}:
        line_missing = missing
assert {k for k in mass if order(k) in (5,13)}==line_missing
assert sum(1 for k in mass if order(k)==5)==1
five = next(k for k in mass if order(k)==5)
c5 = mass[five].numerator*mass[five].denominator
assert c5==100

# The rational Weyl group acts on a Sylow 5-torus A of order 25.
# Commutators of Weyl normalizer lifts belong to the simple derived
# subgroup. Test transitivity there rather than assuming a class fusion.
i = next(i for i,(_,_,d,_) in enumerate(types) if d==25)
y = types[i][0]
A = actual[i]
ix = {key(v):j for j,v in enumerate(A)}
Z = ix[(0,)*4]
assert all(order(key(v)) in (1,5) for v in A)
actions = {tuple(ix[key(w@v%N)] for v in A) for w in W if np.array_equal(w@y,y@w)}
P = np.array(sorted(actions),dtype=int)
Pinv = np.argsort(P,axis=1)
assert len(P)==96
# The orbit graph uses commutators of every pair, so no presentation or
# choice of generators for the rational Weyl group is needed.
comm = set()
for p,pi in zip(P,Pinv):
    for h,hi in zip(P,Pinv):
        comm.add(tuple(p[h[pi[hi]]]))
orbit = [next(j for j in range(25) if j!=Z)]
seen = set(orbit)
for a in orbit:
    for p in comm:
        if p[a] not in seen:
            seen.add(p[a])
            orbit.append(p[a])
assert len(orbit)==24
# All 5-elements are therefore one class in the simple group. Each is
# in only one Sylow 5: that Sylow centralizes it and is unique in C_100
# by Sylow's theorem (here 100 denotes the order, not a cyclic group).
c5simple = c5//2
# The induced simple normalizer has order at least 96/2 on A. Its
# point stabilizer thus acts nontrivially; C_simple(s)/A has order two.
# Its nontrivial action fixes a line in A=F5^2, giving five conjugate
# involutions and hence six unipotents, identity included.
assert len(P)//2//len(orbit)==2 and c5simple==50
five_mass = Q(1+25//5,c5simple)
# The full-group 13-centralizers have odd order, so all elements with
# these semisimple parts have odd order and belong to the simple group.
assert all(mass[k].numerator==1 for k in line_missing if order(k)==13)
thirteen_mass = 2*sum(mass[k] for k in line_missing if order(k)==13)
delta = five_mass+thirteen_mass
D = simple*delta
assert D.denominator==1
print("Tits degree-2925 line control: 5-part mass",five_mass,
      "13-part mass",thirteen_mass,"D",D,"delta",delta,
      "integer margin",325*D-89*simple,flush=True)
```
