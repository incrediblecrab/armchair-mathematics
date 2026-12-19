```python
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import networkx as nx
import numpy as np

target = Q(89,325)
F = 2**24 * 3 * 63 * 255 * 4095
D4 = 211341312
G2 = 4245696

def certificate(title, group, lo):
    d = group*lo
    assert d.denominator == 1
    margin = 325*d-89*group
    print(title, "D >=", int(d), "delta >=", lo, "margin >=", int(margin), flush=True)
    assert margin > 0

# An embedding of Omega^-_8(2) need not extend to an embedding of
# O^-_8(2). Test the simple socle itself, without assuming that it does.
def partitions(n, cap=8):
    if n == 0:
        yield ()
    for i in range(1,min(cap,n)+1):
        for p in partitions(n-i,i):
            yield (i,)+p

def primary_orders(s):
    # For 3 the nontrivial eigenvalues are one self-reciprocal pair.
    # For 7 they are two mutually dual Frobenius orbits of degree three.
    degree = {3:2,7:6}[s]
    orders = set()
    for m in range(1,8//degree+1):
        for nontrivial in partitions(m):
            for fixed in partitions(8-degree*m):
                if any(i%2 and v%2 for i,v in Counter(fixed).items()):
                    continue
                # Dickson invariant = rank(1-g) mod 2.
                if (8-len(fixed))%2:
                    continue
                orders.add(s*(1<<(max(nontrivial+fixed)-1).bit_length()))
    return orders

orders3,orders7 = primary_orders(3),primary_orders(7)
assert 24 not in orders3 and 28 not in orders7
print("Omega_8^-(2) allowed orders for semisimple part 3 or 7:",
      sorted(orders3), sorted(orders7))
# At most one of the two parent 7-subgroup types is covered. Its
# opposite bucket contributes 5/49. Add only the order-28 class in
# the *other* bucket, so the four terms below are disjoint.
certificate("F4(2)/Omega_8^-(2), any embedding", F,
            Q(1,13)+Q(5,49)+Q(1,28)+4*Q(1,48))

# Sharpen the close 118/425 screen for the triality normalizer.
# In K=3D4(2), the nonregular 7-elements have C=1176. Their three
# classes consist of powers of the same cyclic subgroup type:
# |N_K(<s>):C_K(s)|=2, giving phi(7)/2=3 power classes (turn 5).
assert 2352//1176 == 2 and 6//(2352//1176) == 3
# The other type has odd centralizer 49. Therefore orders 14 and 28
# with the latter 7-part cannot occur. All elements of these orders
# in K:3 already belong to K. In F4 each of its two cyclic 7-types
# contributes one class of each order, with centralizers 56 and 28.
certificate("F4(2)/(3D4(2):3), any embedding", F,
            Q(118,425)+Q(1,56)+Q(1,28))

# Obtain ordinary tables for all four abstract possibilities
# L3(3), L3(3):2, U3(3), U3(3):2. Use their actual matrix models as
# nonsingular vector/line stabilizers, then deliberately forget the
# known fusion and test *all* embeddings by the requested matching.
I = np.eye(8,dtype=np.uint8)
flip = np.arange(8)^4
def mul(x,y):
    return (x@y)%3
def inv(x):
    return x.swapaxes(-1,-2)[...,flip,:][...,:,flip]
def root(i,j):
    x = I.copy()
    x[i,j],x[j^4,i^4] = 1,2
    return x
a = mul(root(0,1),mul(root(2,3),root(2,7)))
b = root(1,2)
gg = [a,b,a.T.copy(),b.T.copy()]
digits = 3**np.arange(8,dtype=np.int32)
V = (np.arange(6561)[:,None]//digits%3).astype(np.uint8)
neg = (2*V%3)@digits
norm = np.sum(V[:,:4]*V[:,4:],axis=1)%3
def perm(g,projective):
    p = mul(V,g.T)@digits
    return np.minimum(p,neg[p]) if projective else p
def keys(x):
    return [v.tobytes() for v in x]
def arr(kk):
    return np.frombuffer(b"".join(kk),dtype=np.uint8).reshape(-1,8,8)
def close(gs,cap):
    ix = {I.tobytes()}
    front = I[None,:,:]
    while len(front):
        new = set()
        for g in gs:
            new.update(keys(mul(front,g)))
        new -= ix
        ix.update(new)
        assert len(ix)<=cap
        front = arr(sorted(new))
    return ix
def stabilizer(base,projective):
    pp = [perm(g,projective) for g in gg]
    trans,pts = {base:I},[base]
    for v in pts:
        for p,g in zip(pp,gg):
            w = int(p[v])
            if w not in trans:
                trans[w] = mul(g,trans[v])
                pts.append(w)
    h,rem = divmod(G2,len(pts))
    assert rem==0
    gs,ix = [],{I.tobytes()}
    for v in pts:
        for p,g in zip(pp,gg):
            k = mul(inv(trans[int(p[v])]),mul(g,trans[v]))
            if k.tobytes() not in ix:
                gs.append(k)
                ix = close(gs,h)
        if len(ix)==h:
            break
    assert len(ix)==h
    return gs,arr(sorted(ix))
def ordinary(gs,H):
    ix = {k:i for i,k in enumerate(keys(H))}
    perms = [[ix[k] for k in keys(mul(inv(g),mul(H,g)))] for g in gs]
    table,used = [],set()
    for i,x in enumerate(H):
        if i in used:
            continue
        orb = [i]
        used.add(i)
        for v in orb:
            for p in perms:
                w = p[v]
                if w not in used:
                    used.add(w)
                    orb.append(w)
        y = I
        for o in range(1,14):
            y = mul(y,x)
            if np.array_equal(y,I):
                break
        else:
            raise ArithmeticError("unexpected order")
        assert len(H)%len(orb)==0
        table.append((o,len(H)//len(orb)))
    assert sum(Q(1,c) for _,c in table)==1
    return table

parent = [(o,c) for o,c,m in [
    (1,G2,1),(2,576,1),(3,162,2),(3,729,1),(3,5832,2),
    (4,96,2),(6,18,2),(6,72,2),(7,7,1),(8,8,2),(9,27,3),
    (12,12,2),(13,13,2)] for _ in range(m)]
assert sum(Q(1,c) for _,c in parent)==1
def match(name,table):
    graph = nx.Graph()
    for i,(o,c) in enumerate(parent):
        for j,(r,z) in enumerate(table):
            if r==o and c%z==0:
                graph.add_edge((0,i),(1,j),weight=G2//c)
    matching = nx.max_weight_matching(graph)
    covered = sum(graph[x][y]["weight"] for x,y in matching)
    certificate("G2(3) embedding-independent matching for "+name,G2,1-Q(covered,G2))
for v,name in [(1,"L3(3)"),(2,"U3(3)")]:
    base = int(np.flatnonzero((V[:,3]==V[:,7]) & (norm==v) &
                              (np.arange(6561)<neg))[0])
    for projective in (False,True):
        gs,H = stabilizer(base,projective)
        assert len(H)==(5616 if v==1 else 6048)*(1+projective)
        match(name+(":2" if projective else ""),ordinary(gs,H))

# Remaining small-parent certificates, independent of how any copy
# of the abstract subgroup was constructed.
mo = Counter()
for o,c in parent:
    mo[o] += Q(1,c)
md = {1:Q(1,D4),2:Q(85,258048),3:Q(5,2268),4:Q(89,5376),
      6:Q(1,18),7:Q(9,392),8:Q(1,16),9:Q(1,18),12:Q(1,12),
      13:Q(3,13),14:Q(3,56),18:Q(1,6),21:Q(1,7),28:Q(3,28)}
assert sum(md.values())==sum(mo.values())==1
def absent(group,tab,name,orders):
    certificate(name,group,sum(tab.get(o,Q(0)) for o in orders))

# A possible PSL2(27) contains 3^3:13 with the 13 acting fixed-point-
# freely. Its nontrivial eigencharacters occur in orbits of length 13,
# impossible on the faithful 8-dimensional characteristic-two module.
# The same group cannot lie in G2(3), since it has tori of order 14.
assert (27+1)//2 == 14 and 14 not in mo
v = 1
while pow(3,v,13)!=1:
    v += 1
assert v==3 and 13>8

# With two simple factors in 3D4(2), neither can contain a 13.
# Every remaining simple factor contains a 7. The commuting factor's
# order must divide |C_G(7)|/7 = 168 or 7, forcing L3(2) for both.
# Aut(L3(2) x L3(2)) has no 9 or 13.
absent(D4,md,"3D4(2), multiple simple factors or U3(3):2 or L2(7):2",
       [9,13,18])
absent(D4,md,"3D4(2), L3(3):2 (no 7 or 9)",[7,9,14,18,21,28])
absent(D4,md,"3D4(2), L2(8):3 (Sylow 2 elementary abelian; no 13)",
       [4,8,12,13,28])
absent(D4,md,"3D4(2), L2(13) or PGL2(13) (tori divide 12 or 14)",
       [9,18,21,28])
absent(G2,mo,"G2(3), L2(7) or PGL2(7) (tori divide 6 or 8)",[9,12,13])

# G2(3): an elementary abelian normal 2-group E has rank at most 5
# (the order-64 Sylow contains elements of order 8). Its normalizer
# cannot contain 13: 13 does not divide GL(r,2) and C(13)=13. If it
# contains 7, the 7 acts on E without fixed points since C(7)=7,
# forcing r=3. Its seven nontrivial characters each occur once on
# the 7-dimensional module. The centralizer is therefore a sign group
# of exponent 2 and the quotient embeds in GL3(2); no 9 or 12 occurs.
assert [r for r in range(1,6) if (2**r-1)%7==0]==[3]
assert all((2**r-1)%13 for r in range(1,6))
absent(G2,mo,"G2(3), 2-local with 7",[9,12,13])
absent(G2,mo,"G2(3), 2-local without 7",[7,13])

# In 3D4(2), a normal 3^r, r>=2, cannot be centralized by a 7
# (the two 7-centralizers have 3-parts 1 and 3), nor nontrivially
# normalized by a 7 (r<=3). A 13 would have to act fixed-point-
# freely on 3^r, impossible by the same dimension-eight argument.
assert all((3**r-1)%7 for r in range(1,4))
absent(D4,md,"3D4(2), normal 3^r, r>=2",[7,13,14,21,28])
```
