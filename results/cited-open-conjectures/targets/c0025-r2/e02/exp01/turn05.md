```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod
from sympy import Matrix

# E6, with a chain 0-1-2-3-4 and node 5 attached to 2.
r = 6
nodes = tuple(range(r))
edges = [(0,1),(1,2),(2,3),(3,4),(2,5)]
A = [[2*(i==j) for j in nodes] for i in nodes]
for i,j in edges:
    A[i][j] = A[j][i] = -1
unit = [tuple(int(i==j) for j in nodes) for i in nodes]
def pairing(i,x):
    return sum(a*b for a,b in zip(A[i],x))
def reflect(i,x):
    y = list(x)
    y[i] -= pairing(i,x)
    return tuple(y)

roots = unit[:]
seen = set(roots)
for x in roots:
    for i in nodes:
        y = reflect(i,x)
        if y not in seen:
            seen.add(y)
            roots.append(y)
assert len(roots)==72
ri = {x:i for i,x in enumerate(roots)}
Id = bytes(range(72))
def mul(g,h):
    return h.translate(g+bytes(184))
S = [bytes(ri[reflect(i,x)] for x in roots) for i in nodes]
tau = (4,3,2,1,0,5)
graph = bytes(ri[tuple(x[i] for i in tau)] for x in roots)
@lru_cache(None)
def weyl(gens):
    todo, length = [Id], {Id:0}
    for w in todo:
        for s in gens:
            t = mul(w,s)
            if t not in length:
                length[t] = length[w]+1
                todo.append(t)
    return length
def torus_types(gens,F):
    W = weyl(gens)
    rem = set(W)
    pairs = [(s,mul(F,mul(s,F))) for s in gens]
    answer = []
    for w in W:
        if w not in rem:
            continue
        cc = [w]
        rem.remove(w)
        for t in cc:
            for a,b in pairs:
                u = mul(a,mul(t,b))
                if u in rem:
                    rem.remove(u)
                    cc.append(u)
        answer.append((w,len(cc)))
    assert sum(c for _,c in answer)==len(W)
    return answer

@lru_cache(None)
def matrix(w):
    return Matrix([roots[w[i]] for i in nodes]).T
@lru_cache(None)
def local_data(J):
    rem = set(J)
    walls = []
    while rem:
        todo = [rem.pop()]
        for i in todo:
            for j in J:
                if A[i][j]==-1 and j in rem:
                    rem.remove(j)
                    todo.append(j)
        comp = set(todo)
        theta = max((x for x in roots if all(x[j]>=0 and (not x[j] or j in comp)
                                              for j in nodes)),key=sum)
        h = tuple(pairing(i,theta) for i in nodes)
        walls.append((tuple((i,k) for i,k in enumerate(theta) if k),h))
    return walls

@lru_cache(maxsize=350000)
def canonical(J,d,x):
    # Work in the fundamental alcove for W_J semidirect d*Q_J^vee.
    # Inactive simple-coroot coordinates remain fixed modulo d.
    y = [pairing(i,x) for i in nodes]
    inactive = tuple(x[i]%d for i in nodes if i not in J)
    walls = local_data(J)
    while True:
        for i in J:
            a = y[i]
            if a<0:
                for j in nodes:
                    y[j] -= a*A[j][i]
                break
        else:
            for supp,h in walls:
                a = sum(k*y[i] for i,k in supp)-d
                if a>0:
                    for j in nodes:
                        y[j] -= a*h[j]
                    break
            else:
                return d,inactive,tuple(y[i] for i in J)

def rational_torus(m,q):
    B = q*m-Matrix.eye(m.rows)
    det = abs(int(B.det()))
    cols = list(zip(*B.adjugate().tolist()))
    cols = list(dict.fromkeys(tuple(int(v)%det for v in c) for c in cols))
    zero = (0,)*m.rows
    todo, used = [zero], {zero}
    for x in todo:
        for c in cols:
            y = tuple((v+a)%det for v,a in zip(x,c))
            if y not in used:
                used.add(y)
                todo.append(y)
    assert len(used)==det
    for x in todo:
        h = gcd(det,*x)
        yield det//h,tuple(v//h for v in x)

fold = [(0,4),(1,3),(2,),(5,)]
fold_gens = tuple(S[o[0]] if len(o)==1 else mul(S[o[0]],S[o[1]]) for o in fold)
assert len(weyl(tuple(S)))==51840 and len(weyl(fold_gens))==1152
def fold_matrix(w):
    M = matrix(w)
    return Matrix([[sum(M[I[0],j] for j in J) for J in fold] for I in fold])
def lift(x):
    v = [0]*r
    for a,o in zip(x,fold):
        for i in o:
            v[i] = a
    return tuple(v)

for twisted in (False,True):
    F = graph if twisted else Id
    omit_sets = fold if twisted else [(i,) for i in nodes]
    systems = {}
    for J in [nodes]+[tuple(i for i in nodes if i not in omit) for omit in omit_sets]:
        gens = tuple(S[i] for i in J)
        W = weyl(gens)
        lengths = Counter(k for w,k in W.items() if mul(w,F)==mul(F,w))
        systems[J] = (len(W),lengths,torus_types(gens,F))
    folded_types = torus_types(fold_gens,Id)

    for q in (2,3):
        sc = q**36*prod(q**i-(-1 if twisted and i%2 else 1) for i in (2,5,6,8,9,12))
        center = [z for z in product(range(3),repeat=r)
                  if all(pairing(i,z)%3==0 for i in nodes)
                  and all((q*z[tau[i] if twisted else i]-z[i])%3==0 for i in nodes)]
        Z = len(center)
        assert Z==gcd(3,q+(1 if twisted else -1))
        N = sc//Z
        group = ("2E6" if twisted else "E6")+f"({q})"
        @lru_cache(None)
        def T(w):
            return list(rational_torus(matrix(mul(w,F)),q))
        def flags(J):
            return sum(c*q**k for k,c in systems[J][1].items())

        mass = Counter()
        for w,c in systems[nodes][2]:
            t = T(w)
            count = Counter(canonical(nodes,d,x) for d,x in t)
            for k,v in count.items():
                mass[k] += Fraction(v*c,len(t)*51840)
        assert len(mass)==q**6 and sum(mass.values())==1
        sizes = {}
        ambient = defaultdict(list)
        for k,f in mass.items():
            n = sc*f
            assert n.denominator==1
            sizes[k] = int(n)
            ambient[k[0]].append(int(n))

        for omit in omit_sets:
            J = tuple(i for i in nodes if i not in omit)
            fusion = {}
            for w,_ in systems[J][2]:
                for d,x in T(w):
                    a,b = canonical(J,d,x),canonical(nodes,d,x)
                    assert b in mass and fusion.setdefault(a,b)==b
            counts = Counter(k[0] for k in fusion)
            L = sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in ambient.items())
            hits = set(fusion.values())
            Dsc = sum(v for k,v in sizes.items() if k not in hits)
            degree,rem = divmod(flags(nodes),flags(J))
            assert rem==0 and N%degree==0 and Dsc%Z==0 and L<=Dsc
            D = Dsc//Z
            print(group,"parabolic omit",omit,"degree",degree,"sieve",Fraction(L,sc),
                  "D",D,"delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
            if 325*D<89*N:
                print("STRICT HIT: missed simply connected semisimple blocks",
                      [(k,v) for k,v in sizes.items() if k not in hits],"center",Z)

        # The standard graph-fixed F4(q) embedding in the simple quotient.
        # Unlike a parabolic, a subgroup meeting a semisimple class need not
        # meet all mixed classes above it. Hence this gives only a lower bound.
        hit = set()
        for w,_ in folded_types:
            for d,x0 in rational_torus(fold_matrix(w),q):
                x = lift(x0)
                for z in center:
                    e = lcm(d,3)
                    y = tuple((a*(e//d)+b*(e//3))%e for a,b in zip(x,z))
                    h = gcd(e,*y)
                    k = canonical(nodes,e//h,tuple(a//h for a in y))
                    assert k in mass
                    hit.add(k)
        Lsc = sum(v for k,v in sizes.items() if k not in hit)
        assert Lsc%Z==0
        L = Lsc//Z
        H = q**24*prod(q**i-1 for i in (2,6,8,12))
        assert N%H==0
        print(group,"F4 subgroup","degree",N//H,"semisimple blocks hit",len(hit),
              "of",len(mass),"lower bound",Fraction(L,N),"325L-89|G|",325*L-89*N,
              "EXCLUDED" if 325*L>=89*N else "UNRESOLVED",flush=True)
        T.cache_clear()
        canonical.cache_clear()
```
