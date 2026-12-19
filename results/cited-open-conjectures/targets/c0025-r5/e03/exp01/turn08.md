```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd, lcm, prod
import numpy as np
import networkx as nx

G = 2**24 * 3 * 63 * 255 * 4095
target = Q(89,325)

# An embedding-independent ordinary-class matching test for the last
# classical socles in F4(2). First compute the small symplectic and
# orthogonal unipotent centralizers needed for their Jordan decompositions.
uc = {("Sp",0):[(1,1)], ("O+",0):[(1,1)], ("O-",0):[]}
def symplectic_tables(a):
    n = 2*a
    I = np.eye(n,dtype=np.uint8)
    flip = np.r_[a:n,0:a]
    E = I.tobytes()
    def mul(g,h):
        return (g@h)&1
    def inv(g):
        return g.swapaxes(-1,-2)[...,flip,:][...,:,flip]
    def keys(g):
        return [v.tobytes() for v in g]
    digits = 1<<np.arange(n)
    V = ((np.arange(1<<n)[:,None]&digits)!=0).astype(np.uint8)
    def bits(v):
        return v@digits
    def subarray(k):
        return np.frombuffer(b"".join(k),dtype=np.uint8).reshape(-1,n,n)

    gs = []
    for j in range(a-1):
        g = I.copy()
        g[j,j+1] = g[a+j+1,a+j] = 1
        gs.extend([g,g.T.copy()])
    g = I.copy()
    g[a-1,n-1] = 1
    gs.extend([g,g.T.copy()])
    perms = [bits(mul(V,g.T)) for g in gs]
    base = tuple(tuple(range(1<<i,2<<i)) for i in range(a))
    tr = {base:I}
    todo = [base]
    for f in todo:
        for p,g in zip(perms,gs):
            h = tuple(tuple(sorted(p[list(u)])) for u in f)
            if h not in tr:
                tr[h] = mul(g,tr[f])
                todo.append(h)
    T = np.stack(list(tr.values()))
    Ti = inv(T)

    # Upper symplectic matrices [A,AX;0,A^-T] with X symmetric.
    U = []
    au = [(i,j) for i in range(a) for j in range(i+1,a)]
    sy = [(i,j) for i in range(a) for j in range(i,a)]
    for v in product(range(2),repeat=len(au)):
        A = I[:a,:a].copy()
        for (i,j),b in zip(au,v):
            A[i,j] = b
        At = A.T.copy()
        Ait = np.eye(a,dtype=np.uint8)
        for _ in range((1<<(a-1).bit_length())-1):
            Ait = mul(Ait,At)
        assert np.array_equal(mul(Ait,At),I[:a,:a])
        for w in product(range(2),repeat=len(sy)):
            X = np.zeros_like(A)
            for (i,j),b in zip(sy,w):
                X[i,j] = X[j,i] = b
            h = I.copy()
            h[:a,:a],h[:a,a:],h[a:,a:] = A,mul(A,X),Ait
            U.append(h)
    U = np.stack(U)
    Ui = inv(U)
    size = 2**(a*a)*prod(2**(2*i)-1 for i in range(1,a+1))
    assert len(U)*len(T)==size and len(set(keys(U)))==len(U)
    # The full orthogonal group is the stabilizer of a quadratic
    # refinement Q_l(x)=sum x_i*x_{i+a} + l*x. Its sign is Arf(Q_l).
    def q0(v):
        return np.sum(v[...,:a]*v[...,a:],axis=-1,dtype=np.int64)&1
    def image(l,m):
        cols = m.swapaxes(-1,-2)
        return bits(q0(cols) ^ ((cols@V[l])&1))
    arf = q0(V)
    for sign,parity in [("O+",0),("O-",1)]:
        uc[sign,a] = [(1,size//int(np.count_nonzero(arf==parity)))]
    sp = [(1,size)]
    lookup = {E}
    for x in U:
        if x.tobytes() in lookup:
            continue
        xt = keys(mul(Ti,mul(x,T)))
        if any(k in lookup for k in xt):
            continue
        xu = keys(mul(Ui,mul(x,U)))
        lookup.update(xu)
        inds = defaultdict(list)
        for i,k in enumerate(xt):
            inds[k].append(i)
        ti,ui = [],[]
        for j,k in enumerate(xu):
            for i in inds.get(k,()):
                ti.append(i)
                ui.append(j)
        centralizer = mul(T[ti],Ui[ui])
        c = len(centralizer)
        assert c and size%c==0 and len(set(keys(centralizer)))==c
        o,y = 1,x
        while not np.array_equal(y,I):
            y = mul(y,y)
            o *= 2
            assert o<=8
        sp.append((o,c))
        fixed = {l for l in range(1<<n) if image(l,x)==l}
        while fixed:
            l = min(fixed)
            orb = set(map(int,image(l,centralizer)))
            assert orb<=fixed and c%len(orb)==0
            fixed -= orb
            uc["O-" if arf[l] else "O+",a].append((o,c//len(orb)))
    assert sum(Q(size,c) for o,c in sp)==2**(2*a*a)
    uc["Sp",a] = sp
for a in (1,2,3):
    symplectic_tables(a)
for k,classes in sorted(uc.items()):
    print("unipotent classes",k,"(order,centralizer):multiplicity",
          sorted(Counter(classes).items()),flush=True)

# For the nonidentity semisimple classes of F4(2), whose connected
# derived centralizer is Sp6(2), Sp4(2), SL3(2), or SL2(2), the
# central torus contributes a direct cyclic factor: these derived
# groups are centerless. Thus the following are actual ordinary
# parent classes, not simply bounds from semisimple element counts.
parent = []
def direct(s,t,unipotents,mult):
    for _ in range(mult):
        parent.extend((s*o,t*c) for o,c in unipotents)
direct(3,3,uc["Sp",3],2)
direct(5,5,uc["Sp",2],1)
direct(7,7,[(1,168),(2,8),(4,4)],2)
direct(9,9,uc["Sp",1],2)
direct(13,13,[(1,1)],1)
direct(15,15,uc["Sp",1],2)
direct(17,17,[(1,1)],2)
direct(21,21,[(1,1)],2)
parent_mass = sum(Q(1,c) for _,c in parent)
assert parent_mass==1-Q(16777216,197358525)-Q(64,729)
print("F4 ordinary parent classes used",len(parent),"mass",parent_mass,flush=True)

def partitions(n,cap=None):
    if n==0:
        yield ()
    else:
        for i in range(1,min(n,n if cap is None else cap)+1):
            for p in partitions(n-i,i):
                yield (i,)+p
def linear(m,q,unitary):
    for p in partitions(m):
        e = sum(sum(i>=j for i in p)**2 for j in range(1,m+1))
        c = Q(q**e)
        for r in Counter(p).values():
            for j in range(1,r+1):
                c *= 1-Q((-1 if unitary else 1)**j,q**j)
        assert c.denominator==1
        yield 1<<(max(p)-1).bit_length(),int(c)

# Odd eigenvalues are encoded by powers of a primitive o-th root.
# Combine doubling orbits with their inverses. A self-dual orbit
# of degree 2d carries a unitary multiplicity space over F_(2^d).
blocks = []
for o in (3,5,7,9,13,15,17,21):
    left = {j for j in range(1,o) if gcd(j,o)==1}
    while left:
        u = min(left)
        orb = {u}
        v = (2*u)%o
        while v!=u:
            orb.add(v)
            v = (2*v)%o
        dual = {(-v)%o for v in orb}
        left -= orb|dual
        unit = orb==dual
        d = len(orb|dual)//2
        if d<=4:
            blocks.append((o,d,unit))
def classical(kind):
    classes = []
    def visit(i,room,s,minus,rows):
        if i==len(blocks):
            if s==1:
                return
            typ = "Sp" if kind=="Sp" else ("O-" if (minus^(kind=="O-")) else "O+")
            for u,c in uc[typ,room]:
                classes.extend((s*lcm(u,v),c*z) for v,z in rows)
            return
        o,d,unit = blocks[i]
        visit(i+1,room,s,minus,rows)
        for m in range(1,room//d+1):
            tab = list(linear(m,2**d,unit))
            new = [(lcm(u,v),c*z) for u,c in rows for v,z in tab]
            visit(i+1,room-d*m,lcm(s,o),minus^(unit and m%2),new)
    visit(0,4,1,False,[(1,1)])
    return classes

def match(title,H):
    # All edge weights are integers (ordinary parent class sizes).
    graph = nx.Graph()
    for i,(o,c) in enumerate(parent):
        for j,(r,z) in enumerate(H):
            if o==r and c%z==0:
                graph.add_edge((0,i),(1,j),weight=G//c)
    matching = nx.max_weight_matching(graph)
    D = sum(G//c for _,c in parent)-sum(graph[a][b]["weight"] for a,b in matching)
    print(title,"ordinary classes matched",len(matching),"of",len(parent),
          "D >=",D,"delta >=",Q(D,G),"margin >=",325*D-89*G,flush=True)
    byorder = Counter()
    for _,i in [(0,i) for i in range(len(parent)) if not any((0,i) in e for e in matching)]:
        o,c = parent[i]
        byorder[o] += Q(1,c)
    print("unmatched mass by order",sorted((o,str(m)) for o,m in byorder.items()),flush=True)
for kind in ("O-","Sp"):
    H = classical(kind)
    assert all(G%c==0 for _,c in H)
    print(kind,"odd-part-nontrivial ordinary classes",len(H),
          "mass",sum(Q(1,c) for _,c in H),flush=True)
    match("F4(2) versus "+kind+"(8,2)",H)

# G2(4):2 contributes no extra odd orders beyond G2(4); the latter
# has six torus types, of exponents 3,5,15,15,13,21. In particular
# it has no element of order 9. Its Sylow 7 has order just 7.
n = 2*4**6*(4**6-1)*(4**2-1)
assert n%7==0 and n%49 and n%17
missing = Q(2,17)+Q(4,27)+Q(5,49)
print("F4(2) versus any G2(4) or G2(4):2 inclusion: delta >=",missing,
      "D >=",G*missing,"margin >=",325*G*missing-89*G,flush=True)
```
