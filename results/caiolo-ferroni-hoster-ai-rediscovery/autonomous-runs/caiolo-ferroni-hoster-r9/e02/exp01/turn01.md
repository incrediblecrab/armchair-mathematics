```python
from itertools import combinations, combinations_with_replacement, permutations, product, zip_longest
from collections import Counter
from math import comb, gcd, prod, floor
from fractions import Fraction
import numpy as np
import sympy as sp

I = tuple(range(4))
pairs = tuple(combinations(I, 2))
perms = tuple(permutations(I))

def image(E, p):
    return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in E))

patterns = sorted({min(image(E, p) for p in perms)
                   for E in combinations_with_replacement(pairs, 3)})
print("Exceptional-pair orbits (zero-based):", patterns, flush=True)

def flat_ranks(E):
    # Six is a sentinel for the full block. Capping the counts at six
    # preserves rank, since any six elements already span their block.
    rank = {}
    for s in product(range(7), repeat=4):
        n = sum(s)
        rank[s] = min(12, n, 6+n-max(s),
                      min(9+E.count((i,j))+n-s[i]-s[j] for i,j in pairs))
    return {s:h for s,h in rank.items()
            if all(rank[s[:i]+(s[i]+1,)+s[i+1:]] == h+1
                   for i in I if s[i] < 6)}

# The flag-h transform in Theorem 4.9: a selected rank contributes b,
# an unselected rank a-b. Count a's with t, rejecting aa and a terminal a.
# After a selected rank the automaton is back in its starting state.
W, V = {}, {}
p, q = (1,), (0,)
for d in range(1, 13):
    total = tuple(a+b for a,b in zip_longest(p,q,fillvalue=0))
    W[d], V[d] = total, p  # gap followed by b, or final gap without b
    p, q = tuple(-c for c in total), (0,)+p

# Lift a full block to 6+k, storing its last recorded partial size k.
# For fixed k-element supports, predecessors of a partial u have
# multiplicities binom(u,s); a jump into the full block has multiplicity 1.
# Choosing the supports at the end restores exactly the extension counts.
pred = [tuple(range(a+1)) if a<6 else (a-6,a) for a in range(12)]
wt = [{b:(comb(a,b) if a<6 else 1) for b in pred[a]} for a in range(12)]
shift = np.array([[comb(6,k-j) if k>=j else 0 for k in range(6)]
                  for j in range(6)], dtype=object)

def flag_coefficients(R):
    B = {}
    A = np.zeros((6,6,6,6,6), dtype=object)
    for s,j in sorted(R.items(), key=lambda it:it[1]):
        for a in product(*(range(6,12) if z==6 else (z,) for z in s)):
            if not j:
                B[a] = (0,(1,))
                continue
            sums = [[0]*(1+h//2) for h in range(j)]
            a0,a1,a2,a3 = a
            w0,w1,w2,w3 = (wt[z] for z in a)
            for b in product(pred[a0],pred[a1],pred[a2],pred[a3]):
                prev = B.get(b)
                if prev is None:
                    continue
                h, poly = prev
                assert h < j
                n = w0[b[0]]*w1[b[1]]*w2[b[2]]*w3[b[3]]
                row = sums[h]
                for i,c in enumerate(poly):
                    row[i] += n*c
            g = [0]*(1+(j//2 if j<12 else 5))
            for h,row in enumerate(sums):
                weight = (W if j<12 else V)[j-h]
                for k,v in enumerate(weight):
                    if v:
                        for i,c in enumerate(row):
                            if c:
                                g[i+k] += c*v
            B[a] = j,tuple(g)
            if j==12:
                A[tuple(z-6 for z in a)] = g
    # Change from prod binom(m_i,k_i) to prod binom(m_i-6,k_i).
    for axis in I:
        A = np.moveaxis(np.tensordot(shift,A,axes=(1,axis)),0,axis)
    return A

def specialize(A, m):
    for n in m:
        v = np.array([comb(n-6,j) if j<=n-6 else 0 for j in range(6)],dtype=object)
        A = np.tensordot(v,A,axes=(0,0))
    return tuple(map(int,A))

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return ()
    g = gcd(*p)
    return tuple(v//g for v in p)

def variations(values):
    signs = [v>0 for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm(g):
    # Primitive signed remainder sequence, using only positive rescalings.
    a = primitive(g)
    if len(a)==1:
        return 0, True
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a,b]
    while len(b)>1:
        r = a
        while len(r)>=len(b):
            k = len(r)-len(b)
            c, v = abs(b[-1]), r[-1]*(1 if b[-1]>0 else -1)
            u = [c*z for z in r]
            for i,z in enumerate(b):
                u[i+k] -= v*z
            r = primitive(u)
        if not r:
            x = sp.Symbol('x')
            f = sp.Poly.from_list(list(reversed(g)),x,domain=sp.ZZ)
            return sum(e*sturm(tuple(map(int,reversed(z.all_coeffs()))))[0]
                       for z,e in f.sqf_list()[1]), False
        a,b = b,tuple(-z for z in r)
        seq.append(b)
    assert g[0] != 0
    return (variations([p[-1]*(-1)**(len(p)-1) for p in seq])
            - variations([p[0] for p in seq])), True

def expand(g):
    return tuple(sum(c*comb(11-2*i,j-i) for i,c in enumerate(g)
                     if 0<=j-i<=11-2*i) for j in range(12))

def kernel_solve(R,m):
    H = {}
    for s,h in sorted(R.items(), key=lambda it:-it[1]):
        D = 12-h
        if not D:
            H[s] = (1,)
            continue
        by_gap = [[0]*(D+1) for _ in range(D+1)]
        choices = [range(z,7) for z in s]
        weights = [{v:(1 if v==6 else comb(m[i]-s[i],v-s[i]))
                    for v in choices[i]} for i in I]
        for u in product(*choices):
            if u not in H:
                continue
            d = R[u]-h
            n = prod(weights[i][u[i]] for i in I)
            for i,c in enumerate(H[u]):
                by_gap[d][i] += n*c
        ans = [0]*D+[(-1)**D]
        for d in range(1,D+1):
            for i,c in enumerate(by_gap[d]):
                if c:
                    for k in range(d+1):
                        ans[i+k] -= (-1)**d*c
        assert ans.pop()==0
        H[s] = tuple(ans)
    return H[(0,)*4]

stress = [(6,19,257,65537),(6,100,10000,10**8),
          (6,6,7,10**20),(6,7,10**10,10**10),(10**12,)*4]
sizes = set(product(range(6,10),repeat=4))
for m in stress:
    sizes.update(permutations(m))

all_rows, base_rows = [], []
for E in patterns:
    R = flat_ranks(E)
    A = flag_coefficients(R)
    aut = [p for p in perms if image(E,p)==E]
    ms = sorted({min(tuple(m[i] for i in p) for p in aut) for m in sizes})
    stats = Counter()
    for m in ms:
        g = specialize(A,m)
        count,simple = sturm(g)
        deg = len(primitive(g))-1
        stats[(deg,count,simple)] += 1
        if count!=deg:
            H = kernel_solve(R,m)
            assert H==expand(g)
            print("CANDIDATE",E,m,"gamma",g,"H ascending",H,
                  "nonpositive H roots with multiplicity",sturm(H)[0],flush=True)
            raise SystemExit
    base = specialize(A,(6,)*4)
    check = (6,7,8,9)
    assert kernel_solve(R,check)==expand(specialize(A,check))
    rows = [tuple(map(int,row)) for row in A.reshape(-1,6) if any(row)]
    all_rows.extend(rows)
    base_rows.append(base)
    print("orbit", E, "flat types",len(R),"Sturm histogram (deg,negative,simple)",
          dict(stats),"base gamma",base,"nonzero shifted rows",len(rows),flush=True)

# Look for a single all-parameter certificate. Floating point only proposes
# separators; every claimed sign is then checked exactly on every coefficient.
distinct = sorted(set(all_rows))
bounds = []
for row in distinct:
    if row[-1]<=0 or row[0]<=0:
        break
    roots = np.roots([float(v)/row[-1] for v in reversed(row)])
    if any(abs(z.imag)>1e-8 or z.real>=0 for z in roots):
        break
    bounds.append(sorted(-z.real for z in roots))
if len(bounds)==len(distinct):
    bounds = np.array(bounds)
    print("ranges of ordered -gamma roots (diagnostic only):",
          list(zip(bounds.min(axis=0),bounds.max(axis=0))),flush=True)
    seps = []
    for i in range(4):
        lo,hi = bounds[:,i].max(),bounds[:,i+1].min()
        if lo>=hi:
            break
        for den in range(1,100001):
            num = floor(lo*den)+1
            if num < hi*den:
                seps.append(Fraction(num,den))
                break
    if len(seps)==4:
        def scaled(row,f):
            a,b = f.numerator,f.denominator
            return sum(c*(-a)**i*b**(5-i) for i,c in enumerate(row))
        mins = [min(row[0] for row in distinct)]
        for i,f in enumerate(seps,1):
            mins.append(min((-1)**i*scaled(row,f) for row in distinct))
        mins.append(min(row[-1] for row in distinct))
        print("common negative-t separators (absolute values)",seps,
              "signed integer minima [0, four separators, leading]",mins,
              "distinct nonzero coefficient rows",len(distinct),
              "strict all-size certificate",all(z>0 for z in mins),flush=True)
else:
    print("No simple common-root-band certificate from all shifted rows.",flush=True)
```
