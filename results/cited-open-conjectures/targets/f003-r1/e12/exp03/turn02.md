```python
from collections import Counter
from itertools import product
from math import gcd
from sympy import primerange, primitive_root

# Enumerate T-conjugacy classes, T=PSL(2,q). For s in Aut(T),
# the only possible normally generated group is G=<T,s>, and s^G=s^T.
# A nonidentity central stabilizer element in a faithful primitive action
# has C_G(s)=G_c, so testing its class action loses no such action.
def field(q):
    p = next(p for p in primerange(2, q+1) if q % p == 0)
    d, t = 0, q
    while t % p == 0:
        t //= p
        d += 1
    assert t == 1
    if d == 1:
        return p, d, int(primitive_root(p)), [[(a+b)%p for b in range(q)] for a in range(q)], [[a*b%p for b in range(q)] for a in range(q)]
    digits = [tuple(a//p**i % p for i in range(d)) for a in range(q)]
    def encode(v):
        return sum(a*p**i for i,a in enumerate(v))
    add = [[encode([(x+y)%p for x,y in zip(A,B)]) for B in digits] for A in digits]
    for coeff in product(range(p), repeat=d):
        if not coeff[0]:
            continue
        def times_x(a):
            A = digits[a]
            return encode([((A[i-1] if i else 0)-A[-1]*coeff[i])%p for i in range(d)])
        powers = [1]
        while True:
            x = times_x(powers[-1])
            if x in powers:
                break
            powers.append(x)
        if x == 1 and len(powers) == q-1:
            log = {v:i for i,v in enumerate(powers)}
            mul = [[powers[(log[a]+log[b])%(q-1)] if a and b else 0 for b in range(q)] for a in range(q)]
            return p, d, p, add, mul
    raise AssertionError(q)

alphabet = bytes(range(256))
def tab(x):
    return x + alphabet[len(x):]
def inv(x):
    a = bytearray(len(x))
    for i,j in enumerate(x):
        a[j] = i
    return bytes(a)
def compiled_conj(g):
    return inv(g), tab(g)
def conj(c, x):
    gi, gt = c
    return gi.translate(tab(x)).translate(gt)

def proper_block(actions):
    n = len(actions[0])
    seen = bytearray(n*n)
    for b in range(1,n):
        if seen[b]:
            continue
        queue = [b]
        seen[b] = 1
        parent = list(range(n))
        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        for pair in queue:
            i,j = divmod(pair,n)
            parent[root(i)] = root(j)
            for a in actions:
                h,k = a[i],a[j]
                hk = h*n+k if h<k else k*n+h
                if not seen[hk]:
                    seen[hk] = 1
                    queue.append(hk)
        size = sum(root(i)==root(0) for i in range(n))
        if size != n:
            return size
    return None

def dense_test(table):
    import numpy as np
    A = np.asarray(table, dtype=np.int64)
    n = len(A)
    assert np.array_equal(np.sort(A,axis=0), np.broadcast_to(np.arange(n)[:,None],A.shape))
    assert np.array_equal(np.sort(A,axis=1), np.broadcast_to(np.arange(n),A.shape))
    eq = [1<<i for i in range(n)]
    for i in range(n):
        eq[int(A[0,i])] ^= 1<<i
        eq[int(A[i,0])] ^= 1<<i
    piv = {}
    for r in eq+[1]:
        while r:
            k = r.bit_length()-1
            if k not in piv:
                piv[k] = r
                break
            r ^= piv[k]
    basis = []
    for i in range(n):
        if i not in piv:
            v = 1<<i
            for k in sorted(piv):
                if (piv[k]&v).bit_count()%2:
                    v ^= 1<<k
            assert not v&1 and all((v&r).bit_count()%2==0 for r in eq)
            basis.append(v)
    print("kernel",len(basis))
    if len(basis)>14:
        print("NOT EXHAUSTED")
        return
    words = [0]
    for b in basis:
        words += [v^b for v in words]
    count = matches = 0
    for v in words:
        if v.bit_count() != (n-1)//2:
            continue
        count += 1
        w = np.array([v>>i&1 for i in range(n)],dtype=np.int64)
        u = 2*w-1
        u[0] = 0
        square = np.zeros(n,dtype=np.int64)
        np.add.at(square,A.ravel(),np.outer(u,u).ravel())
        if np.array_equal(square,u):
            assert u.sum()==0 and np.any(u)
            matches += 1
            print("WITNESS table",table,"u",u.tolist(),"square",square.tolist(),flush=True)
    print("target weight words",count,"integer matches",matches)

totals = Counter()
def inspect(q, sector, X, gen, s):
    n = len(X)
    ix = {x:i for i,x in enumerate(X)}
    assert X[0] == s
    perms = [compiled_conj(g) for g in gen+[s]]
    acts = [[ix[conj(h,x)] for x in X] for h in perms]
    block = proper_block(acts)
    row = [ix[conj(compiled_conj(y),s)] for y in X]
    images = {}
    collision = None
    for i,v in enumerate(row):
        if v in images and collision is None:
            collision = (images[v],i,v)
        images[v] = i
    # Cycle lengths in the natural projective-line representation.
    unseen = set(range(q+1))
    cycles = []
    while unseen:
        x = min(unseen)
        length = 0
        while x in unseen:
            unseen.remove(x)
            length += 1
            x = s[x]
        cycles.append(length)
    print("q",q,"sector(diagonal, Frobenius exponent)",sector,"natural cycles",sorted(cycles),
          "n",n,"block",block,"row image",len(images),"collision",collision,flush=True)
    totals["eligible classes"] += 1
    totals["primitive"] += block is None
    if block is None and len(images)==n:
        totals["primitive latin"] += 1
        cols = [[ix[conj(compiled_conj(y),x)] for x in X] for y in X]
        dense_test([list(r) for r in zip(*cols)])

def scan(q, full):
    p,d,z,add,mul = field(q)
    I = bytes(range(q+1))
    minus = [row.index(0) for row in add]
    J = bytes([q]+[minus[mul[a].index(1)] for a in range(1,q)]+[0])
    gens = [bytes(add[p**i]+[q]) for i in range(d)]+[J]
    F = bytes([power(a,p,mul) for a in range(q)]+[q])
    D = bytes(mul[z]+[q])
    size = q*(q*q-1)//gcd(2,q-1)
    ct = [compiled_conj(g) for g in gens]
    def orbit(s):
        X, known = [s], {s}
        for x in X:
            for h in ct:
                y = conj(h,x)
                if y not in known:
                    known.add(y)
                    X.append(y)
        return X
    if full:
        T, seen = [I], {I}
        tabs = [tab(g) for g in gens]
        for x in T:
            for t in tabs:
                y = x.translate(t)
                if y not in seen:
                    seen.add(y)
                    T.append(y)
        assert len(T)==size
    f = I
    for j in range(d):
        if full:
            for diag in range(gcd(2,q-1)):
                h = f.translate(tab(D)) if diag else f
                left = {x.translate(tab(h)) for x in T}
                for s in sorted(left):
                    if s not in left:
                        continue
                    X = orbit(s)
                    assert all(x in left for x in X)
                    left.difference_update(X)
                    if 65<=len(X)<=513 and len(X)%4==1:
                        inspect(q,(diag,j),X,gens,s)
                assert not left
        elif j:
            # For these q all NONIDENTITY PGL elements have T-index >513,
            # or have even T-index (which cannot divide our odd n).
            # Thus s^ord(f)=1. Projective Hilbert 90 makes s PGL-conjugate
            # to f. Its PGL centralizer is PGL(2,t), t the fixed-field size.
            e = d//gcd(d,j)
            t = p**gcd(d,j)
            fixed = t*(t*t-1)//(2 if p%2 and e%2 else 1)
            n = size//fixed
            if 65<=n<=513 and n%4==1:
                reps = [f]
                if p%2 and e%2==0:
                    reps.append(conj(compiled_conj(D),f))
                for i,s in enumerate(reps):
                    X = orbit(s)
                    assert len(X)==n
                    inspect(q,("pure field orbit "+str(i),j),X,gens,s)
        f = f.translate(tab(F))

def power(a,k,mul):
    x = 1
    for _ in range(k):
        x = mul[x][a]
    return x

for q in sorted(set(primerange(5,32))|{4,8,9,16,25,27}):
    scan(q,True)
for q in (32,49,64,81):
    scan(q,False)
# For remaining primes q>=37, nontrivial PGL elements have T-index
# >=q(q-1)/2, already too large. For remaining nonprimes q>=121,
# a nontrivial linear power gives the same bound, and pure field twists
# have T-index >=sqrt(q)*(q+1)/2 >513.
print("PSL2 totals",dict(totals))
```
