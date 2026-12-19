```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

labels = "ABCDEFXYZ"
E = range(9)
U = (1 << 9) - 1
lex = (2, 4, 5, 6, 7, 8)  # C,E,F,X,Y,Z
points = [(0,0,1), (1,0,1), (3,0,1), (0,1,1), (2,1,1), (7,1,1),
          (2,1,3), (21,3,10), (19,2,7)]
subs = [tuple(a for a in range(m + 1) if not a & ~m) for m in range(U + 1)]
pc = int.bit_count

def mask(indices):
    return sum(1 << i for i in indices)

def name(m):
    return "".join(labels[i] for i in E if m >> i & 1) or "empty"

def build_chi(res):
    chi = {}
    for I in combinations(E, 3):
        (a,b,c), (d,e,f), (h,i,j) = [points[k] for k in I]
        v = a*(e*j-f*i) - b*(d*j-f*h) + c*(d*i-e*h)
        if I == (6,7,8):
            assert v == 0
            v = res
        for T in permutations(I):
            parity = sum(x > y for x,y in combinations(T, 2)) % 2
            chi[T] = (-1)**parity * ((v > 0) - (v < 0))
    # Full Grassmann-Pluecker sign condition, not just a count of incidences.
    for I in combinations(E, 2):
        for J in combinations(E, 4):
            terms = {(-1)**k * chi.get(I+(j,), 0) * chi[J[:k]+J[k+1:]]
                     for k,j in enumerate(J)}
            assert (1 in terms) == (-1 in terms), (res, I, J)
    return chi

def rhs(bases):
    rank = [max(pc(a & mask(B)) for B in bases) for a in range(U + 1)]
    exps = {}
    for K in range(U):
        if any(rank[K | (1 << i)] == rank[K] for i in E if not K >> i & 1):
            continue
        if any(rank[K ^ (1 << i)] < rank[K] for i in E if K >> i & 1):
            continue
        # Whitney subset expansion of the characteristic polynomials.
        s = 3 - rank[K]
        beta = (-1)**(s-1) * sum((-1)**pc(a) * (3-rank[K|a]) for a in subs[U^K])
        dual_rank = pc(K) - rank[K]
        mu = (-1)**dual_rank * sum((-1)**pc(a) for a in subs[K]
                                    if pc(a)+rank[K^a]-rank[K] == dual_rank)
        exps[K] = beta * mu
    target = 1
    for K,e in exps.items():
        target *= ((4**pc(U^K)-1)//3)**e
    return exps, target

def determinant(A):
    A = [row[:] for row in A]
    n, prev, sign = len(A), 1, 1
    for k in range(n-1):
        if not A[k][k]:
            i = next((i for i in range(k+1,n) if A[i][k]), None)
            if i is None:
                return 0
            A[k], A[i] = A[i], A[k]
            sign = -sign
        top = A[k]
        piv = top[k]
        for i in range(k+1,n):
            row = A[i]
            x = row[k]
            for j in range(k+1,n):
                row[j], rem = divmod(piv*row[j] - x*top[j], prev)
                assert rem == 0
            row[k] = 0
        prev = piv
    return sign*A[-1][-1]

for res in (-1, 1):
    chi = build_chi(res)
    bases = [B for B in combinations(E,3) if chi[B]]
    assert len(bases) == 76
    exps, target = rhs(bases)
    print("resolution", res, "cyclic-flat exponents", {name(K):v for K,v in exps.items()},
          "RHS", target, flush=True)

    # A tope is unbounded iff it extends a signed cocircuit at infinity.
    unbounded_masks = set()
    for i,j in combinations(E,2):
        vals = [chi.get((i,j,k), 0) for k in E]
        z = mask(k for k in E if not vals[k])
        for sign in (-1,1):
            p = mask(k for k in E if vals[k] == sign)
            unbounded_masks.update(p|a for a in subs[z])

    vertex_rules = []
    for B in bases:
        rules = []
        for e in E:
            if e in B:
                continue
            T = tuple(sorted(B+(e,)))
            C = {j:(-1)**k * chi[T[:k]+T[k+1:]] for k,j in enumerate(T)}
            s = next(k for k,j in enumerate(lex) if C.get(j,0))
            # The extended dual cocircuit is a lift circuit with g sign
            # eps[s]*C[lex[s]]. Orthogonality at the g-positive B-vertex
            # forces its e sign, since B is zero there.
            rules.append((1 << e, s, -C[e]*C[lex[s]]))
        vertex_rules.append((mask(B),rules))

    dets, traces = Counter(), Counter()
    for eps in product((-1,1), repeat=6):
        faces = defaultdict(set)
        for z,rules in vertex_rules:
            pos = sum(bit for bit,s,v in rules if eps[s]*v > 0)
            for a in subs[z]:
                # Boolean interval at this normal-crossing vertex. Deduplicate
                # by zero set within each tope, including the tope itself.
                faces[pos|a].update(subs[z])
        Btop = sorted(faces.keys() - unbounded_masks)
        assert (len(faces),len(Btop)) == (122,48)
        idx = {p:i for i,p in enumerate(Btop)}
        A = [[0]*48 for _ in Btop]
        for i,p in enumerate(Btop):
            assert sum((-1)**(3-pc(z)) for z in faces[p]) == 1
            for z in faces[p]:
                w = 3**(3-pc(z))
                for sep in subs[z]:
                    j = idx.get(p^sep)
                    if j is not None:
                        A[i][j] += (-2)**pc(sep) * w
        assert all(A[i][j] == A[j][i] for i in range(48) for j in range(i))
        d = determinant(A)
        dets[d] += 1
        traces[sum(A[i][i] for i in range(48))] += 1
        if d != target:
            print("MISMATCH: chi(X,Y,Z) =", res, "eps(C,E,F,X,Y,Z) =", eps,
                  "det =", d, "RHS =", target, "bounded positive masks =", Btop, flush=True)
    print("resolution", res, "exact determinant multiplicities", dict(dets),
          "trace multiplicities", dict(sorted(traces.items())), flush=True)
```
