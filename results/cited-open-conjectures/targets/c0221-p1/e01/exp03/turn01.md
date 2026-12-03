```python
from collections import defaultdict
from functools import lru_cache
from math import factorial, prod
import sympy as sp
from sympy.polys.matrices import DomainMatrix

def dm(A):
    return DomainMatrix.from_Matrix(A)

def sparse(m, n, entries):
    return sp.SparseMatrix(m, n, {ij: v for ij, v in entries.items() if v})

def orient(blocks):
    inv = sum(a > b for i, a in enumerate(blocks) for b in blocks[i+1:])
    return tuple(sorted(blocks)), (-1)**inv

def deletion_pencil(s):
    X = []
    def visit(i, blocks):
        if i == s:
            if len(blocks) >= 4:
                X.append((0, tuple(sorted(blocks + (0,)*(5-len(blocks))))))
            return
        bit = 1 << i
        for j, b in enumerate(blocks):
            visit(i+1, blocks[:j] + (b | bit,) + blocks[j+1:])
        if len(blocks) < 5:
            visit(i+1, blocks + (bit,))
    visit(0, ())
    X.sort()
    Y = set()
    edges = []
    for _, blocks in X:
        col = []
        for j, b in enumerate(blocks):
            S = b
            while S:
                rem = b ^ S
                if rem or 0 not in blocks:
                    out, sign = orient(blocks[:j] + (rem,) + blocks[j+1:])
                    key = (S, out)
                    Y.add(key)
                    col.append((key, sign, rem.bit_count()))
                S = (S-1) & b
        edges.append(col)
    Y = sorted(Y)
    yi = {k: i for i, k in enumerate(Y)}
    return X, Y, [[(yi[k], sign, t) for k, sign, t in col] for col in edges]

def orbit_tools(keys):
    index = {x: j for j, x in enumerate(keys)}
    @lru_cache(None)
    def action(a, b):
        mask = (1 << a) | (1 << b)
        def swap(z):
            return z ^ mask if ((z >> a) ^ (z >> b)) & 1 else z
        out = []
        for S, blocks in keys:
            dest, sign = orient(tuple(map(swap, blocks)))
            out.append((index[swap(S), dest], sign))
        return out

    def orbits(groups, twist):
        ops = [action(a,b) for g in groups for a,b in zip(g,g[1:])]
        signs = [0]*len(keys)
        fold = [0]*len(keys)
        good = []
        for root in range(len(keys)):
            if signs[root]:
                continue
            signs[root] = 1
            members = [root]
            consistent = True
            for i in members:
                for op in ops:
                    j, edge = op[i]
                    v = twist*edge*signs[i]
                    if not signs[j]:
                        signs[j] = v
                        members.append(j)
                    elif signs[j] != v:
                        consistent = False
            if consistent:
                good.append([(i, signs[i]) for i in members])
                for i in members:
                    fold[i] = len(good)*signs[i]
        return good, fold
    return orbits

def partitions(n, top):
    if not n:
        yield ()
    for k in range(min(n, top), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

def test(s):
    X, Y, edges = deletion_pencil(s)
    ox, oy = orbit_tools(X), orbit_tools(Y)
    totals = [0]*4
    print("s =", s, "matrix =", (len(Y),len(X)), flush=True)
    print("shape Specht_dim source_multiplicity classical_rank obstruction_rank formal_rank")
    for shape in partitions(s, s):
        rows = [list(range(sum(shape[:i]), sum(shape[:i+1]))) for i in range(len(shape))]
        cols = [[r[j] for r in rows if j < len(r)] for j in range(shape[0])]
        f = factorial(s)//prod(shape[i]-j + sum(t > j for t in shape[i+1:])
                               for i in range(len(shape)) for j in range(shape[i]))

        # K = column antisymmetrizer, H = row symmetrizer.
        # Signed orbit sums span im K. Folding computes H up to invertible
        # diagonal row scaling. Choose independent columns of H K on the source.
        K, _ = ox(cols, -1)
        HX, foldX = ox(rows, 1)
        d = defaultdict(int)
        for j, orbit in enumerate(K):
            for i, z in orbit:
                h = foldX[i]
                if h:
                    d[abs(h)-1,j] += z*(1 if h > 0 else -1)
        piv = dm(sparse(len(HX), len(K), d)).rref()[1]
        k = len(piv)
        if not k:
            continue

        HY, foldY = oy(rows, 1)
        a, b = defaultdict(int), defaultdict(int)
        for j, p in enumerate(piv):
            for i, z in K[p]:
                for y, sign, t in edges[i]:
                    h = foldY[y]
                    if h:
                        ij = (abs(h)-1, j)
                        w = z*sign*(1 if h > 0 else -1)
                        a[ij] += w
                        b[ij] += w*t
        A, B = (sparse(len(HY), k, d) for d in (a,b))
        keep = list(dm(A.row_join(B).T).rref()[1])
        A, B = (T.extract(keep, list(range(k))) for T in (A,B))
        r = dm(A).rank()
        first = dm(A.row_join(sp.zeros(A.rows,k)).col_join(B.row_join(A))).rank()-2*r

        # A nonzero minor of size <= bound has degree <= bound. Thus
        # bound+1 distinct exact evaluations determine the formal rank.
        bound = min(A.shape)
        generic = r
        for q in range(1, bound+1):
            if generic == bound:
                break
            generic = max(generic, dm(A+q*B).rank())
        print(shape, f, k, r, first, generic, flush=True)
        for j, v in enumerate((k,r,first,generic)):
            totals[j] += f*v
    assert totals[0] == len(X)
    print("TOTAL source, classical rank, first-order obstruction rank, formal rank:",
          totals, flush=True)

for s in (6,7):
    test(s)
```
