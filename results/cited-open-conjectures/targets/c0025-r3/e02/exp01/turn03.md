```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
import numpy as np

# Enumerate Sp8(2) classes without a character-table installation.
# For one GL8 representative A, each A-invariant nonsingular alternating
# form contributes weight 1/|C_GL(A)|. Congruent forms give the same
# symplectic representative up to conjugacy, so process them in orbits.
n = 8
Id = [1 << i for i in range(n)]
H = 2**16 * prod(2**i - 1 for i in (2,4,6,8))
pairs = list(combinations(range(n), 2))

def apply(cols, x):
    y = 0
    while x:
        b = x & -x
        y ^= cols[b.bit_length()-1]
        x ^= b
    return y

def rem(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length()-p.bit_length())
    return x

def mul(x,y):
    return apply([x << i for i in range(y.bit_length())], y)

def power(f,k):
    p = 1
    for _ in range(k):
        p = mul(p,f)
    return p

def reverse(f):
    return int(bin(f)[2:][::-1],2)

irrs = []
for d in range(1,9):
    for f in range((1<<d)+1, 2<<d, 2):
        if all(rem(f,g) for g in irrs if 2*(g.bit_length()-1)<=d):
            irrs.append(f)

# Dual elementary divisors must occur with the same multiplicities.
atoms = []
for f in irrs:
    d, g = f.bit_length()-1, reverse(f)
    if f > g:
        continue
    for k in range(1, n//d+1):
        a = [(f,k)] if g==f else [(f,k),(g,k)]
        if len(a)*d*k <= n:
            atoms.append((len(a)*d*k,a))

def types(start=0, left=n, parts=()):
    if not left:
        yield parts
    for i in range(start,len(atoms)):
        size, atom = atoms[i]
        if size <= left:
            yield from types(i,left-size,parts+tuple(atom))

def gl_centralizer(parts):
    by_f = defaultdict(list)
    for f,k in parts:
        by_f[f].append(k)
    c = 1
    for f,ks in by_f.items():
        q = 1 << (f.bit_length()-1)
        ms = list(Counter(ks).values())
        e = sum(min(a,b) for a in ks for b in ks)-sum(m*(m+1)//2 for m in ms)
        c *= q**e * prod(q**j-1 for m in ms for j in range(1,m+1))
    return c

def pull_columns(A):
    rows = [sum(((v>>i)&1)<<j for j,v in enumerate(A)) for i in range(8)]
    def wedge(x,y):
        return sum(((((x>>i)&(y>>j))^((x>>j)&(y>>i)))&1)<<t
                   for t,(i,j) in enumerate(pairs))
    return [wedge(rows[i],rows[j]) for i,j in pairs]

def kernel(cols):
    piv, basis = {}, []
    for j,w in enumerate(cols):
        x = 1 << j
        while w:
            k = w.bit_length()-1
            if k not in piv:
                piv[k] = (w,x)
                break
            v,y = piv[k]
            w ^= v
            x ^= y
        if not w:
            basis.append(x)
    return basis

def canonical_symplectic(A, F):
    rows = [0]*8
    for t,(i,j) in enumerate(pairs):
        if F>>t & 1:
            rows[i] ^= 1<<j
            rows[j] ^= 1<<i
    def B(x,y):
        return (apply(rows,x)&y).bit_count()%2
    U, E, L = Id[:], [], []
    while U:
        x = U.pop(0)
        j = next((j for j,y in enumerate(U) if B(x,y)),None)
        if j is None:
            return None
        y = U.pop(j)
        U = [z^(B(z,y)*x)^(B(z,x)*y) for z in U]
        E.append(x)
        L.append(y)
    S = E+L
    inv = {apply(S,i):i for i in range(256)}
    return [inv[apply(A,x)] for x in S]

def form_orbits(parts):
    start = 0
    blocks, A = [], []
    for f,k in parts:
        p = power(f,k)
        d = p.bit_length()-1
        blocks.append((f,k,p,d,start))
        A.extend(rem(2<<i,p)<<start for i in range(d))
        start += d
    assert start == 8
    pc = pull_columns(A)
    bs = kernel([w^(1<<i) for i,w in enumerate(pc)])
    piv = {v.bit_length()-1:(v,1<<i) for i,v in enumerate(bs)}
    def coords(x):
        y = 0
        while x:
            v,b = piv[x.bit_length()-1]
            x ^= v
            y ^= b
        return y

    def centralizing_maps():
        for i,(f,k,p,d,s) in enumerate(blocks):
            for u in range(2,1<<d):
                if rem(u,f):
                    M = Id[:]
                    M[s:s+d] = [rem(u<<l,p)<<s for l in range(d)]
                    yield M
            for j,(g,h,r,e,t) in enumerate(blocks):
                if j==i or g!=f:
                    continue
                v = power(f,max(0,h-k))
                for b in range((f.bit_length()-1)*min(h,k)):
                    M = Id[:]
                    for l in range(d):
                        M[s+l] ^= rem(v<<(b+l),r)<<t
                    yield M

    maps = set()
    for M in centralizing_maps():
        pc = pull_columns(M)
        cols = tuple(coords(apply(pc,v)) for v in bs)
        if any(c!=1<<i for i,c in enumerate(cols)):
            maps.add(cols)
    dim = len(bs)
    N = 1<<dim
    nums = np.arange(N,dtype=np.int32)
    perms = []
    for cols in maps:
        P = np.zeros(N,dtype=np.int32)
        for j in range(0,dim,8):
            tab = np.array([apply(cols[j:j+8],i) for i in range(1<<min(8,dim-j))],
                           dtype=np.int32)
            P ^= tab[(nums>>j)&255]
        perms.append(P)
    visited = np.zeros(N,dtype=bool)
    for k in range(N):
        if visited[k]:
            continue
        visited[k] = True
        front = np.array([k],dtype=np.int32)
        size = 1
        while len(front):
            new = []
            for p in perms:
                q = p[front]
                q = q[~visited[q]]
                if len(q):
                    visited[q] = True
                    new.append(q)
                    size += len(q)
            if not new:
                break
            front = np.concatenate(new)
        S = canonical_symplectic(A,apply(bs,k))
        if S is not None:
            yield S, size

def transvection():
    A = Id[:]
    A[4] ^= 1
    return A

entries = []
for parts in types():
    m = Counter(parts)
    # These two GL types each comprise just one Sp class:
    # in characteristic two each nonzero vector defines one transvection.
    if m[(3,1)]==8:
        entries.append((Id,Q(1,H)))
    elif m[(3,1)]==6 and m[(3,2)]==1:
        entries.append((transvection(),Q(255,H)))
    else:
        c = gl_centralizer(parts)
        entries.extend((A,Q(mult,c)) for A,mult in form_orbits(parts))

assert sum(w for A,w in entries)==1
assert all(w.numerator==1 for A,w in entries)
print("H class count:",len(entries)," total mass:",sum(w for A,w in entries))
print("Natural column bytes (e0,...,e3,f0,...,f3) and H centralizer:")
for A,w in entries:
    print(bytes(A).hex(),w.denominator)
```
