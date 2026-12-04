```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import lcm
import sympy as sp

n = 5
edges = tuple((i, 5+(i+s)%5) for i in range(5) for s in (0, 1, 2))
ei = {v: i for i, v in enumerate(edges)}
V = tuple(range(10))
R = tuple(5*(x//5)+(x+1)%5 for x in V)
J = tuple(5*(1-x//5)+(-x)%5 for x in V)
C = tuple(5*(1-x//5)+(x+(1 if x < 5 else -1))%5 for x in V)

def mul(p, q):
    return tuple(p[j] for j in q)

def power(p, k):
    v = V
    for _ in range(k):
        v = mul(v, p)
    return v

def cycles(p):
    seen = set()
    for x in range(len(p)):
        if x not in seen:
            row = []
            while x not in seen:
                row.append(x)
                seen.add(x)
                x = p[x]
            yield tuple(row)

label = {mul(power(R, a), mul(power(J, b), power(C, e))): (a,b,e)
         for a,b,e in product(range(5), range(2), range(2))}
G = frozenset(label)
assert len(G) == 20 and all(mul(p,q) in G for p in G for q in G)
ep = {p: tuple(ei[tuple(sorted((p[u],p[v])))] for u,v in edges) for p in G}
t = sp.symbols("t")

@cache
def series(p):
    vc, ec = list(cycles(p)), list(cycles(ep[p]))
    q = lcm(*(len(x) for x in vc))
    eps = 1 if p[0] < 5 else -1
    d = len(ec)-len(vc)+int(eps == 1)
    # One equation per vertex orbit, using incidence at a single representative.
    columns = [tuple(sum(row[0] in edges[i] for i in col) for row in vc) for col in ec]
    columns.sort(key=lambda col: next(i for i,x in enumerate(col) if x))
    end = [max(j for j,col in enumerate(columns) if col[i]) for i in range(len(vc))]

    def count(m):
        @cache
        def rec(j, rem):
            if j == len(columns):
                return int(not any(rem))
            col = columns[j]
            upper = min(v//c for c,v in zip(col,rem) if c)
            forced = [rem[i]//col[i] for i in range(len(vc)) if end[i] == j]
            if any(rem[i] % col[i] for i in range(len(vc)) if end[i] == j):
                return 0
            if forced and (max(forced) != min(forced) or forced[0] > upper):
                return 0
            return sum(rec(j+1, tuple(v-k*c for v,c in zip(rem,col)))
                       for k in ([forced[0]] if forced else range(upper+1)))
        out = rec(0, (m,)*len(vc))
        rec.cache_clear()
        return out

    # Ehrhart period divides q; (1-t^q)^(d+1) times the series has degree < B.
    B = q*(d+1)
    L = [count(m) for m in range(max(B,3))]
    A = sp.Poly((1-t**q)**(d+1),t)
    num = sum(sum(int(A.nth(j))*L[m-j] for j in range(0,m+1,q))*t**m for m in range(B))
    D = sp.cancel((1-t)*(1-eps*t)*sp.prod(1-t**len(c) for c in ec)/
                  sp.prod(1-t**len(c) for c in vc))
    phi = sp.cancel(num*D/A.as_expr())
    phi2 = sum(int(sp.Poly(D,t).nth(j))*L[2-j] for j in range(3))
    return q, d, tuple(L[:3]), sp.factor(D), sp.factor(phi), phi2

types = {}
for p,(a,b,e) in sorted(label.items(), key=lambda z:z[1]):
    key = (b, e, 0 if b else int(a != 0))
    types.setdefault(key, []).append(p)
f = {}
for key, elts in types.items():
    # Compute independently even for elements with the same cyclic subgroup.
    rows = {series(p) for p in elts}
    assert len(rows) == 1
    q,d,L,D,phi,phi2 = rows.pop()
    print("R^a J^b C^e", [label[p] for p in elts], "order",q,"dim fixed",d,
          "L(0..2)",L,"D",D,"full numerator",phi,"phi2",phi2, flush=True)
    for p in elts:
        f[p] = phi2

linear = {(u,v): sum(f[p]*u**b*v**e for p,(a,b,e) in label.items())//20
          for u,v in product((1,-1),repeat=2)}
assert all(20*m == sum(f[p]*u**b*v**e for p,(a,b,e) in label.items())
           for (u,v),m in linear.items())
two = {}
for v in (1,-1):
    # Both Fourier frequencies give the same answer: the four nonidentity
    # rotations have common trace and sum of their 2D character values is -2.
    s = sum(v**e*(2*f[power(C,e)]-2*f[mul(R,power(C,e))]) for e in range(2))
    assert s % 20 == 0
    two[v] = s//20
print("phi2: linear multiplicities keyed by (J,C)",linear,
      "; 2D multiplicity for EACH frequency 1,2 keyed by C",two)
assert sum(linear.values())+4*sum(two.values()) == f[V]
neg, = [k for k,m in linear.items() if m < 0]
assert min(two.values()) >= 0 and linear[neg] == -1

matches = [p for p in permutations(range(5)) if all((i,5+j) in ei for i,j in enumerate(p))]
masks = [sum(1<<ei[i,5+j] for i,j in enumerate(p)) for p in matches]
mi = {v:i for i,v in enumerate(masks)}
act = {g: tuple(mi[sum(1<<ep[g][i] for i in range(15) if x>>i&1)] for x in masks) for g in G}
root = (1<<len(matches))-1
avoid = [sum(1<<i for i,x in enumerate(masks) if not (x>>j&1)) for j in range(15)]
faces, stack = {root}, [root]
while stack:
    F = stack.pop()
    for c in avoid:
        z = F & c
        if z and z not in faces:
            faces.add(z)
            stack.append(z)

def verts(F):
    return [i for i in range(len(matches)) if F>>i&1]

def support(F):
    return [e for j,e in enumerate(edges) if F & ~avoid[j]]

def dimension(F):
    E = support(F)
    unseen, cc = set(V), 0
    while unseen:
        cc += 1
        st = [unseen.pop()]
        while st:
            x = st.pop()
            nbr = {v if x == u else u for u,v in E if x in (u,v)} & unseen
            unseen -= nbr
            st.extend(nbr)
    return len(E)-len(V)+cc

dim = {F:dimension(F) for F in faces}
faces = sorted((F for F in faces if dim[F]>1), key=lambda F:(dim[F],F.bit_count(),F))
print("all nonempty faces by dimension",dict(sorted(Counter(dim.values()).items())))
stab = {F:frozenset(g for g in G if all(F>>act[g][i]&1 for i in verts(F))) for F in faces}
fix = {g:sum(1<<i for i,j in enumerate(act[g]) if i==j) for g in G}

def close(gens):
    h, todo = {V}, [V]
    while todo:
        p = todo.pop()
        for g in gens:
            z = mul(p,g)
            if z not in h:
                h.add(z)
                todo.append(z)
    return frozenset(h)

I = frozenset([V])
groups, stack = {I}, [I]
while stack:
    H = stack.pop()
    for g in G-H:
        K = close((*H,g))
        if K not in groups:
            groups.add(K)
            stack.append(K)

stats = Counter()
failsets = []
for H in sorted(groups,key=lambda H:(len(H),sorted(label[g] for g in H))):
    mult = sum(f[p]*neg[0]**label[p][1]*neg[1]**label[p][2] for p in H)
    assert mult % len(H) == 0
    mult //= len(H)
    bad = []
    for F in faces:
        W = F
        for g in H & stab[F]:
            W &= fix[g]
        if not W:
            bad.append(F)
    stats[len(H),mult<0,not bad] += 1
    if mult >= 0:
        continue
    failsets.append(set(bad))
    gens = []
    for p in sorted(H,key=lambda g:(g not in (R,J,C,mul(J,C)),label[g])):
        if p not in close(gens):
            gens.append(p)
    print("NEGATIVE H generators", [label[p] for p in gens], "|H|",len(H),
          "negative multiplicity",mult,"bad faces by dim",dict(sorted(Counter(dim[F] for F in bad).items())))
    for F in dict.fromkeys([bad[0]] + [x for x in bad if dim[x] == 5][:1]):
        elems = verts(F)
        print("  dim",dim[F],"matching vertices",[matches[i] for i in elems],
              "nontrivial stabilizer actions",
              [(label[g],tuple(elems.index(act[g][i]) for i in elems)) for g in sorted(H&stab[F]) if g!=V])
print("subgroups by (order,negative in degree 2,face-valid)",dict(sorted(stats.items())))
common = set.intersection(*failsets)
if common:
    F = min(common,key=lambda F:(dim[F],F.bit_count(),F))
    print("one common obstruction for ALL negative subgroups: dim",dim[F],
          "matchings",[matches[i] for i in verts(F)])
print("DONE")
```
