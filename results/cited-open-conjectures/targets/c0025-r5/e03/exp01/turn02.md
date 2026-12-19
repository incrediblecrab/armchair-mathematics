```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd, lcm
from pathlib import Path
import numpy as np
from sympy import Matrix

# Only check standard public installation locations for an offline table library.
for root in ("/usr/share/gap/pkg", "/usr/local/share/gap/pkg",
             "/opt/homebrew/share/gap/pkg", "/usr/share/sagemath/gap/pkg"):
    p = Path(root)
    if p.is_dir():
        print("Offline character-table packages:", [str(x) for x in p.glob("[cC][tT][bB]*")])

G = 2**12 * (2**8 + 2**4 + 1) * (2**6 - 1) * (2**2 - 1)
B = 4096 * 7
I = np.eye(4, dtype=int)
simple = np.array([[1,-1,0,0], [0,1,-1,0], [0,0,1,-1], [0,0,1,1]])
cartan = simple @ simple.T
diagram = [2,1,3,0]
roots = {}
for k in product(range(3), repeat=4):
    a = np.array(k) @ simple
    if a @ a == 2:
        roots[k] = a
assert len(roots) == 12

# Exact semisimple-part masses, with root systems of the centralizers.
S = []
for i in range(4):
    s = I.copy()
    s[i] -= cartan[i]
    S.append(s)
def closure(identity, generators):
    todo = [identity]
    seen = {identity.tobytes()}
    for a in todo:
        for s in generators:
            b = a @ s
            if b.tobytes() not in seen:
                seen.add(b.tobytes())
                todo.append(b)
    return todo
W = closure(I,S)
assert len(W) == 192
sigma = I[:, diagram]
remaining = {(w @ sigma).tobytes(): w @ sigma for w in W}
tori = []
while remaining:
    key = next(iter(remaining))
    y = remaining.pop(key)
    todo = [y]
    for a in todo:
        for s in S:
            k = (s @ a @ s).tobytes()
            if k in remaining:
                todo.append(remaining.pop(k))
    A = Matrix(2*y-I)
    d = abs(int(A.det()))
    tori.append((len(todo), d, np.array((A.inv()*d).tolist(), dtype=int).T))
N = lcm(*(d for _,d,_ in tori))
mass = defaultdict(Q)
canonical = {}
wall = np.stack(W)
for size,d,gens in tori:
    zero = (0,)*4
    todo, seen = [zero], {zero}
    for v in todo:
        for g in gens:
            k = tuple((v+g) % d)
            if k not in seen:
                seen.add(k)
                todo.append(k)
    assert len(todo) == d
    for v in todo:
        a = np.array(v)*(N//d)
        k = tuple(a)
        if k not in canonical:
            orb = list(map(tuple, wall @ a % N))
            canonical.update(dict.fromkeys(orb,min(orb)))
        mass[canonical[k]] += Q(size,192*d)
assert sum(mass.values()) == 1

# For connected C=C_G(s), the unipotent count is |C|_2^2, so the
# reduced numerator and denominator of the mass are |C|_2 and |C|_{2'}.
order_mass = defaultdict(Q)
ss_types = Counter()
for k,m in mass.items():
    o = N//reduce(gcd,k,N)
    if o == 1:
        continue
    fixed = [v for a,v in roots.items() if np.array(a) @ cartan @ k % N == 0]
    c = m.numerator * m.denominator
    u = m.numerator**2
    if not fixed:
        label, counts = "torus", {1:1}
    elif all(a @ b == 0 for i,a in enumerate(fixed) for b in fixed[:i]):
        # A product of algebraic A1 factors, possibly permuted by Frobenius.
        label, counts = f"A1^{len(fixed)}", {1:1, 2:u-1}
    else:
        assert len(fixed) == 3 and u == 64
        # A2(2) has 7*3 transvections; 2A2(2) has 9*1. The other
        # nonidentity unipotents have a single Jordan block of length 3.
        if c % 7 == 0:
            assert c % 9 != 0  # rules out even the adjoint unitary derived group
            label, inv = "A2(2)", 21
        else:
            label, inv = "2A2(2)", 9
        counts = {1:1, 2:inv, 4:u-1-inv}
    assert sum(counts.values()) == u
    ss_types[o,label,c] += 1
    for v,n in counts.items():
        order_mass[o*v] += Q(n,c)
print("3D4(2) nonidentity semisimple types (order, root type, centralizer):",
      sorted(ss_types.items()), flush=True)

# Compute the remaining (unipotent) classes by Bruhat double counting.
# In the split D4 module over F8, basis order is e1,...,e4,f1,...,f4.
def mul(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v
M = np.array([[mul(a,b) for b in range(8)] for a in range(8)], dtype=np.uint8)
pow2 = [1]
for j in range(6):
    pow2.append(mul(2,pow2[-1]))
E = np.eye(8, dtype=np.uint8)
def root_pair(a):
    i,j = np.flatnonzero(a)
    return int(i + (4 if a[i] < 0 else 0)), int(j + (4 if a[j] > 0 else 0))
def ops(orbit,t):
    result = []
    for a in orbit:
        i,j = root_pair(roots[a])
        result.append((i,j,t))
        t = mul(t,t)
    return result
def right(u, op):
    v = u.copy()
    for i,j,t in op:
        v[:,:,j] ^= M[t,v[:,:,i]]
        v[:,:,i^4] ^= M[t,v[:,:,j^4]]
    return v
def conj(u, op):
    v = right(u,op)
    for i,j,t in op:
        v[:,i,:] ^= M[t,v[:,j,:]]
        v[:,j^4,:] ^= M[t,v[:,i^4,:]]
    return v

rem = set(roots)
orbits = []
while rem:
    a = min(rem)
    orbit = []
    while a in rem:
        rem.remove(a)
        orbit.append(a)
        b = [0]*4
        for i,j in enumerate(diagram):
            b[j] = a[i]
        a = tuple(b)
    orbits.append(orbit)
orbits.sort(key=lambda x: sum(x[0]))
U = E[None,:,:]
for orbit in orbits:
    U = np.concatenate([right(U,ops(orbit,t)) for t in range(2 if len(orbit)==1 else 8)])
idx = {a.tobytes():i for i,a in enumerate(U)}
assert len(idx) == len(U) == 4096
actions = []
def add_action(v):
    actions.append([idx[a.tobytes()] for a in v])
for orbit in orbits:
    for t in ([1] if len(orbit)==1 else [1,2,4]):
        add_action(conj(U,ops(orbit,t)))
ex = simple[0] + 2*simple[2] + 4*simple[3]
ex = np.r_[ex,-ex]
scal = np.array([[pow2[(b-a)%7] for b in ex] for a in ex], dtype=np.uint8)
add_action(M[U,scal])

lab = [-1]*4096
orbs = []
for i in range(4096):
    if lab[i] >= 0:
        continue
    z = len(orbs)
    todo = [i]
    lab[i] = z
    for j in todo:
        for p in actions:
            k = p[j]
            if lab[k] == -1:
                lab[k] = z
                todo.append(k)
    orbs.append(todo)
cb = [B//len(x) for x in orbs]

def reflection(a):
    i,j = root_pair(a)
    p = np.arange(8)
    p[i],p[j] = p[j],p[i]
    p[i^4],p[j^4] = p[j^4],p[i^4]
    return p
n0,n1,n2,n3 = map(reflection,simple)
weyl = [np.arange(8)]
seen = {weyl[0].tobytes()}
for p in weyl:
    for s in (n1,n0[n2[n3]]):
        q = p[s]
        if q.tobytes() not in seen:
            seen.add(q.tobytes())
            weyl.append(q)
assert len(weyl) == 12

transport = defaultdict(Q)
bruhat_order = 0
for p in weyl:
    hits = Counter()
    for i,v in enumerate(U[:,p,:][:,:,p]):
        j = idx.get(v.tobytes())
        if j is not None:
            hits[lab[i],lab[j]] += 1
    inter = 7*sum(hits.values())
    bruhat_order += B**2//inter
    for (a,b),n in hits.items():
        transport[a,b] += Q(n*cb[a]*cb[b],inter)
assert bruhat_order == G
todo = set(range(len(orbs)))
unip = []
while todo:
    a = min(todo)
    same = {b for b in range(len(orbs)) if transport[a,b]}
    c = transport[a,a]
    assert c.denominator == 1 and same <= todo
    assert all(transport[b,d] == c for b in same for d in same)
    todo -= same
    v = U[orbs[a][0]]
    o = 1
    while not np.array_equal(v,E):
        v = np.bitwise_xor.reduce(M[v[:,:,None],v[None,:,:]], axis=1)
        o *= 2
        assert o <= 16
    unip.append((o,int(c)))
    order_mass[o] += 1/c
assert sum(Q(G,c) for _,c in unip) == 2**24
assert sum(order_mass.values()) == 1
print("3D4(2) unipotent classes (order, centralizer):", sorted(unip))
print("3D4(2) complete ordinary order masses:",
      [(o,str(m)) for o,m in sorted(order_mass.items())])

def sieve(H,admissible):
    missing = sorted(o for o in order_mass if not admissible(o))
    lo = sum(order_mass[o] for o in missing)
    Dlo = lo*G
    assert Dlo.denominator == 1
    print(H, "forced missing orders",missing,"delta >=",lo,
          "integer margin >=",325*Dlo-89*G)
sieve("G2(2)=U3(3):2",lambda o: 12096%o==0 and o%9!=0)
sl28 = {1,2,3,7,9}
prodorders = {lcm(a,b) for a in (1,2,3) for b in sl28}
sieve("S3 x L2(8)",lambda o: o in prodorders)
for h,size in [("(7 x L3(2)):2",7*168*2),
               ("7^2:SL2(3)",49*24),
               ("3^(1+2).2S4",27*48),
               ("13:4",52)]:
    sieve(h,lambda o: size%o==0)
T = 2**11*3**3*5**2*13
Dcontrol = 4921344
print("Supplied Tits line control:", Q(Dcontrol,T), 325*Dcontrol-89*T)
```
