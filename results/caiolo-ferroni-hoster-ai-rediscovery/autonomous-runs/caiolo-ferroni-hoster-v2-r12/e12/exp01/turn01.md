```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import signal
import numpy as np
import sympy as sp

# F4 = F2[w]/(w^2+w+1), with w encoded by 2. Two bits per coordinate.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
MT = np.array(M, dtype=np.uint8)
INV = (0,1,3,2)
EVEN = sum(1 << (2*i) for i in range(9))
def twice(v):
    a, b = v & EVEN, (v >> 1) & EVEN
    return b | ((a ^ b) << 1)
N = 4**9
D = [twice(v) for v in range(N)]
SCALE = (None, range(N), D, [v ^ D[v] for v in range(N)])

def coordinates(X):
    """Coordinates in the greedy column basis; projectively normalize."""
    piv = {}
    out = []
    k = 0
    for v in X:
        z = 0
        while v:
            i = (v.bit_length()-1)//2
            a = (v >> (2*i)) & 3
            if i not in piv:
                e = 1 << (2*k)
                u = INV[a]
                piv[i] = SCALE[u][v], SCALE[u][z ^ e]
                z = e
                k += 1
                break
            v0, z0 = piv[i]
            v ^= SCALE[a][v0]
            z ^= SCALE[a][z0]
        assert z
        i = (z.bit_length()-1)//2
        out.append(SCALE[INV[z >> (2*i)]][z])
    return k, tuple(sorted(out))

def sections(k, X):
    """Actual column masks cut out by all projective hyperplanes of span(X)."""
    X = np.array(X, dtype=np.uint32)
    rows = np.zeros((1,len(X)), dtype=np.uint8)
    counts = Counter()
    for i in range(k):
        a = ((X >> (2*i)) & 3).astype(np.uint8)
        h = rows ^ a
        packed = np.packbits(h == 0, axis=1, bitorder='little')
        width = packed.shape[1]
        keys, freq = np.unique(packed.view('V'+str(width)).ravel(), return_counts=True)
        for key, n in zip(keys, freq):
            counts[int.from_bytes(key.tobytes(), 'little')] += int(n)
        if i+1 < k:
            rows = np.concatenate((rows, h, rows ^ MT[2,a], rows ^ MT[3,a]))
    assert sum(counts.values()) == (4**k-1)//3
    return counts

def selected(X, mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(X[b.bit_length()-1])
        mask ^= b
    return tuple(out)

def make_case(p,s):
    points = []
    for A in product((2,3), repeat=p):
        for b in (1,2,3):
            if b in A:
                continue
            for a in (2,3):
                for B in product(tuple(x for x in (1,2,3) if x != a), repeat=s):
                    points.append((1, *A, b, a, *B))
    index = {x:i for i,x in enumerate(points)}
    n = len(points)
    assert len(index) == n == (2**p+2)*2**(s+1)
    first, second = list(range(1,1+p)), list(range(p+3,p+s+3))
    ops = []
    for I in (first,second):
        ops.extend(('swap',i,j) for i,j in zip(I,I[1:]))
    ops.extend(('add',i,p+2) for i in second)  # b_i <- b_i + a
    ops.append(('trans',second[0],second[1]))  # b_i <- b_i + b_j + c
    if p >= 3:
        ops.append(('three',*first[:3]))      # fixes each constant first arm
    tables = []
    for op,i,j,*rest in ops:
        perm = []
        for x in points:
            y = list(x)
            if op == 'swap':
                y[i],y[j] = y[j],y[i]
            elif op == 'add':
                y[i] ^= y[j]
            elif op == 'trans':
                y[i] ^= y[j] ^ y[0]
            else:
                y[i] ^= y[j] ^ y[rest[0]]
            perm.append(index[tuple(y)])
        assert len(set(perm)) == n
        lut = []
        for start in range(0,n,8):
            row = [0]*256
            for a0 in range(1,256):
                t = a0 & -a0
                j0 = start+t.bit_length()-1
                row[a0] = row[a0 ^ t] | ((1 << perm[j0]) if j0<n else 0)
            lut.append(row)
        tables.append(lut)
    X = tuple(sum(a << (2*i) for i,a in enumerate(x)) for x in points)
    return X, tables

def orbit_sections(counts, tables):
    todo = dict(counts)
    while todo:
        m, w = todo.popitem()
        stack = [m]
        while stack:
            a = stack.pop()
            digits = a.to_bytes(len(tables[0]), 'little')
            for table in tables:
                b = sum(row[d] for row,d in zip(table,digits))
                if b in todo:
                    stack.append(b)
                    w += todo.pop(b)
        yield m,w

@lru_cache(None)
def uniform(k,n):
    f = []
    for mask in range(1 << max(0,k-1)):
        j, a = n, 1
        while mask:
            i = mask.bit_length()
            a *= comb(j,i)
            j = i
            mask ^= 1 << (i-1)
        f.append(a)
    return tuple(f)

@lru_cache(maxsize=8192)
def add_coloop(k,f):
    # A chain in L(M) x {0,1} is determined by the cut at which the
    # coloop enters and the ranks of the projected chain in L(M).
    out = []
    for mask in range(1 << k):
        ranks = [i+1 for i in range(k) if mask >> i & 1]
        v = 0
        for cut in range(len(ranks)+1):
            t = 0
            for j,i in enumerate(ranks):
                a = i - (j >= cut)
                if 0 < a < k:
                    t |= 1 << (a-1)
            v += f[t]
        out.append(v)
    return tuple(out)

def assemble(k, X, weighted_sections):
    types = Counter()
    for mask,w in weighted_sections:
        types[solve(selected(X,mask))] += w
    acc = [0]*(1 << (k-1))
    for (j,f),w in types.items():
        ff = f+f if j else f
        for t in range(1,len(ff)):
            acc[t] += w*ff[t]
    acc[0] = 1
    for t in range(1,len(acc)):
        # Each flag whose largest flat has rank j lies in exactly
        # (4^(k-j)-1)/3 ambient hyperplanes, even for nonspanning traces.
        div = (4**(k-t.bit_length())-1)//3
        acc[t], rem = divmod(acc[t], div)
        assert not rem
    return tuple(acc)

@lru_cache(maxsize=20000)
def core(k,X):
    return assemble(k,X,sections(k,X).items())

@lru_cache(maxsize=30000)
def solve(X):
    k, Y = coordinates(X)
    n = len(Y)
    if n == k or k <= 2:
        return k, uniform(k,n)
    used = 0
    for v in Y:
        supp = (v | (v >> 1)) & EVEN
        if supp & (supp-1):
            used |= supp
    keep = [i for i in range(k) if used >> (2*i) & 1]
    l = len(keep)
    if l < k:
        Z = tuple(sorted(sum(((v >> (2*i)) & 3) << (2*j)
                             for j,i in enumerate(keep)) for v in Y if v & (used | (used<<1))))
        kk,f = solve(Z)
        assert kk == l
        for j in range(l,k):
            f = add_coloop(j,f)
        return k,f
    if n == k+1:
        return k, uniform(k,n)  # no coloops, nullity one: a circuit
    return k, core(k,Y)

def certificate(r,f):
    # Expand (C^{-1} Z(-x))_{0,1} by chains, C_gap=(-1)^gap[gap+1]_x.
    # Combining the two choices for whether the inverse chain ends at
    # the top leaves [last gap]_x, not [last gap+1]_x.
    H = [0]*r
    for t in range(1 << (r-1)):
        ranks = [0]+[i+1 for i in range(r-1) if t >> i & 1]+[r]
        a = [1]
        for lo,hi in zip(ranks,ranks[1:]):
            width = hi-lo+(hi != r)
            b = [0]*(len(a)+width-1)
            for i,c in enumerate(a):
                for j in range(width):
                    b[i+j] += c
            a = b
        sign = (-1)**(t.bit_count()+r+1)
        for i,c in enumerate(a):
            H[i] += sign*f[t]*c
    assert H == H[::-1]
    d = (r-1)//2
    g = []
    for i in range(d+1):
        g.append(H[i]-sum(g[j]*comb(r-1-2*j,i-j) for j in range(i)))
    # Independent flag-h reconstruction (Theorem 4.9).
    h = list(f[:1 << (r-1)])
    for i in range(r-1):
        for t in range(len(h)):
            if t >> i & 1:
                h[t] -= h[t ^ (1 << i)]
    g2 = [0]*(d+1)
    for t in range(1 << (r-2)):
        if not (t & (t << 1)):
            g2[t.bit_count()] += h[(len(h)-1)^t]
    assert g == g2
    y = sp.Symbol('y')
    Q = sp.Poly.from_list(g,y,domain=sp.QQ)
    F = Q.sqf_part()
    zero = int(F.eval(0) == 0)
    if zero:
        F = F.exquo(sp.Poly(y,y,domain=sp.QQ))
    chain = F.sturm()
    def variations(at):
        v = []
        for P in chain:
            z = (P.LC()*(-1)**P.degree() if at == -1 else
                 P.LC() if at == 1 else P.eval(0))
            if z:
                v.append(1 if z > 0 else -1)
        return sum(a!=b for a,b in zip(v,v[1:]))
    a,b,c = [variations(i) for i in (-1,0,1)]
    return dict(r=r,Q_desc=g,sturm=(a,b,c),distinct_neg_zero_pos=(a-b,zero,b-c),
                sqfree_degree=Q.sqf_part().degree(),
                intervals=Q.intervals(eps=sp.Rational(1,100)),
                H_ascending=H if a-b+zero != Q.sqf_part().degree() else None)

class Budget(Exception):
    pass
def stop(*args):
    raise Budget
signal.signal(signal.SIGALRM,stop)
signal.alarm(280)
try:
    for p,s in ((2,2),(2,3),(3,2),(2,4),(3,3),(4,2)):
        start = monotonic()
        X,G = make_case(p,s)
        k = coordinates(X)[0]
        assert k == p+s+3
        orbits = list(orbit_sections(sections(k,X),G))
        print("start", (p,s), "rank",k,"points",len(X),"hyperplane-trace orbits",len(orbits),flush=True)
        f = assemble(k,X,orbits)
        print("flat counts", (p,s), [1]+[f[1<<i] for i in range(k-1)]+[1],flush=True)
        for r in range(7,k+1):
            print((p,s),certificate(r,f),flush=True)
        print("seconds",round(monotonic()-start,2),flush=True)
        solve.cache_clear()
        core.cache_clear()
except Budget:
    print("Time budget reached in", (p,s), "completed cases are printed above.",flush=True)
finally:
    signal.alarm(0)
```
