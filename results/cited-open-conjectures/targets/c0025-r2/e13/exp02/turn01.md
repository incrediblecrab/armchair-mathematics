```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
import numpy as np

# F4 = F2[a]/(a^2+a+1), with a encoded as 2. Addition is XOR.
F = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
inv = [0,1,3,2]
I = np.eye(6, dtype=np.uint8)
I8 = np.eye(8, dtype=np.uint8)
J = I[np.arange(6) ^ 1]
B8 = I8[::-1]
G = 4**9 * prod(4**(2*i)-1 for i in (1,2,3))
Horder = 4**6 * (4**6-1) * (4**2-1)

def mm(A, B):
    return np.bitwise_xor.reduce(F[A[:,:,None], B[None,:,:]], axis=1)

def kernel(A):
    A = A.copy()
    m, n = A.shape
    piv = []
    for c in range(n):
        r = len(piv)
        nz = np.flatnonzero(A[r:,c])
        if not len(nz):
            continue
        j = r + nz[0]
        A[[r,j]] = A[[j,r]]
        A[r] = F[inv[A[r,c]], A[r]]
        v = A[:,c].copy()
        v[r] = 0
        A ^= F[v[:,None], A[r].copy()]
        piv.append(c)
    free = [j for j in range(n) if j not in piv]
    K = np.zeros((len(free),n), np.uint8)
    K[:,piv] = A[:len(piv),free].T
    K[np.arange(len(free)),free] = 1
    return K, free

def digits(h):
    x = np.arange(4**h, dtype=np.int32)
    return np.array([((x >> (2*i)) & 3).astype(np.uint8)
                     for i in range(h)], dtype=np.uint8).reshape(h,len(x))

# One member of each hyperbolic pair in each wedge monomial.
# The other twelve coordinates in ker(contraction) disappear modulo V wedge omega.
tr = np.array(list(product((0,1),(2,3),(4,5))))
def spin(A):
    S = np.zeros((8,8), np.uint8)
    for p in permutations(range(3)):
        u,v,w = (A[tr[:,i,None], tr[None,:,p[i]]] for i in range(3))
        S ^= F[F[u,v],w]
    return S

def norm(V):
    return np.bitwise_xor.reduce(F[V[:4],V[:3:-1]], axis=0)

def checkform(S):
    assert not np.any(norm(S)) and np.array_equal(mm(mm(S.T,B8),S),B8)

# These long and short root elements generate Sp6(4).
for i in range(6):
    for j in range(6):
        if i == j:
            continue
        for t in (1,2):
            A = I.copy()
            A[i,j] = t
            if (i ^ 1) != j:
                A[j ^ 1,i ^ 1] = t
            assert np.array_equal(mm(mm(A.T,J),A),J)
            checkform(spin(A))

def fixed(A):
    S = spin(A)
    checkform(S)
    K, _ = kernel(S ^ I8)
    return int(np.count_nonzero(norm(mm(K.T,digits(len(K)))) == 1))

degree = fixed(I)
assert degree == G // Horder == 16320
print("group order, stabilizer order, norm-one vectors:", G, Horder, degree, flush=True)

# Enumerate GL6(4) rational canonical types which can preserve an alternating form.
M = F.tolist()
def polymul(f,g):
    v = [0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            v[i+j] ^= M[x][y]
    return tuple(v)

def divisible(f,g):
    v = list(f)
    for k in range(len(f)-len(g),-1,-1):
        a = v[k+len(g)-1]
        for j,b in enumerate(g):
            v[k+j] ^= M[a][b]
    return not any(v)

def reciprocal(f):
    return tuple(M[inv[f[0]]][v] for v in f[::-1])

irreds = []
primary = []
for d in range(1,7):
    for a in product(range(4), repeat=d):
        if not a[0]:
            continue
        f = a+(1,)
        g = reciprocal(f)
        if d > 3 and f != g:
            continue
        if any(divisible(f,h) for h in irreds if 2*(len(h)-1) <= d):
            continue
        irreds.append(f)
        if f <= g:
            primary.append((f,) if f == g else (f,g))

def partitions(n, top):
    if not n:
        yield ()
    for i in range(min(n,top),0,-1):
        for p in partitions(n-i,i):
            yield (i,)+p

def types(left=6, start=0):
    if not left:
        yield ()
        return
    for i in range(start,len(primary)):
        fs = primary[i]
        cost = len(fs)*(len(fs[0])-1)
        for k in range(1,left//cost+1):
            for p in partitions(k,k):
                if fs == ((1,1),) and any(j%2 and v%2 for j,v in Counter(p).items()):
                    continue
                for tail in types(left-k*cost,i+1):
                    yield tuple((f,p) for f in fs)+tail

def representative(typ):
    A = np.zeros((6,6),np.uint8)
    off = 0
    centralizer = 1
    for f,p in typ:
        r = 4**(len(f)-1)
        mult = Counter(p)
        e = sum(sum(i>=j for i in p)**2 for j in range(1,max(p)+1))
        e -= sum(v*(v+1)//2 for v in mult.values())
        centralizer *= r**e * prod(r**j-1 for v in mult.values() for j in range(1,v+1))
        for b in p:
            h = (1,)
            for _ in range(b):
                h = polymul(h,f)
            n = len(h)-1
            L = A[off:off+n,off:off+n]
            L[np.arange(1,n),np.arange(n-1)] = 1
            L[:,-1] = h[:-1]
            off += n
    assert off == 6
    return A,centralizer

ii,jj = np.array(list(combinations(range(6),2))).T
Alt = np.zeros((15,6,6),np.uint8)
Alt[np.arange(15),ii,jj] = Alt[np.arange(15),jj,ii] = 1
Units = np.eye(36,dtype=np.uint8).reshape(36,6,6)
pairindex = {p:i for i,p in enumerate(zip(ii,jj))}
def matchings(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for rest in matchings(t[1:i]+t[i+1:]):
                yield (pairindex[t[0],t[i]],)+rest
matches = list(matchings(tuple(range(6))))

def standardize(A,B):
    W = I.copy()
    rows = []
    while len(W):
        v = W[0]
        a = mm(mm(W,B),v[:,None])[:,0]
        j = np.flatnonzero(a)[0]
        w = F[inv[a[j]], W[j]]
        rows.extend((v,w))
        U = np.delete(W,[0,j],axis=0)
        W = U ^ F[mm(mm(U,B),w[:,None]),v] ^ F[mm(mm(U,B),v[:,None]),w]
    P = np.array(rows).T
    assert np.array_equal(mm(mm(P.T,B),P),J)
    return mm(mm(P.T,B)[np.arange(6)^1],mm(A,P))

rng = np.random.default_rng(224)
def form_orbits(A):
    E = np.array([mm(mm(A.T,B),A)^B for B in Alt])
    K,free = kernel(E[:,ii,jj].T)
    h = len(K)
    V = digits(h)
    coords = mm(K.T,V)
    pf = np.zeros(V.shape[1],np.uint8)
    for i,j,k in matches:
        pf ^= F[F[coords[i],coords[j]],coords[k]]
    left = pf != 0
    if not np.any(left):
        return

    # Group invariant forms by isometrically equivalent copies of A.
    # An arbitrary subgroup of the GL-centralizer suffices: every form
    # is still counted, even if some true orbits split into pieces.
    Bs = np.zeros((h,6,6),np.uint8)
    Bs[:,ii,jj] = Bs[:,jj,ii] = K
    E = np.array([(mm(A,C)^mm(C,A)).ravel() for C in Units])
    End = kernel(E.T)[0].reshape(-1,6,6)
    maps = []
    shifts = 4**np.arange(h,dtype=np.int32)
    for _ in range(7):
        while True:
            a = rng.integers(0,4,len(End),dtype=np.uint8)
            C = np.bitwise_xor.reduce(F[a[:,None,None],End],axis=0)
            if len(kernel(C)[0]) == 0:
                break
        L = np.array([mm(mm(C.T,B),C)[ii[free],jj[free]] for B in Bs])
        lut = F[np.arange(4)[:,None,None], L[None,:,:]].astype(np.int32) @ shifts
        perm = np.zeros(V.shape[1],np.int32)
        for j in range(h):
            perm ^= lut[V[j],j]
        maps.append(perm)
    for x in np.flatnonzero(left):
        if not left[x]:
            continue
        front = np.array([x],dtype=np.int32)
        left[x] = False
        size = 1
        while len(front):
            y = np.concatenate([p[front] for p in maps])
            front = np.unique(y[left[y]])
            left[front] = False
            size += len(front)
        B = np.zeros((6,6),np.uint8)
        B[ii,jj] = B[jj,ii] = coords[:,x]
        yield size, fixed(standardize(A,B))

counts = defaultdict(Fraction)
counts[1,degree] = 1
T = I.copy()
T[0,1] = 1
# Each rank-one symplectic unipotent is x -> x+B(x,v)v for a unique nonzero v.
counts[2,fixed(T)] += 4**6-1
num_types = 0
for typ in types():
    num_types += 1
    if typ in ((((1,1),(1,)*6),), (((1,1),(2,1,1,1,1)),)):
        continue
    A,c = representative(typ)
    P = A.copy()
    order = 1
    while not np.array_equal(P,I):
        P = mm(P,A)
        order += 1
        assert order <= 1000
    for n,f in form_orbits(A):
        # GL orbit-stabilizer, double-counting (matrix, invariant form).
        counts[order,f] += Fraction(G*n,c)

assert all(Fraction(v).denominator == 1 for v in counts.values())
assert sum(counts.values()) == G
assert sum(f*v for (o,f),v in counts.items()) == G  # exactly one norm-one orbit
miss = sorted((o,int(v)) for (o,f),v in counts.items() if not f)
D = sum(v for o,v in miss)
print("GL types:",num_types)
print("missed element counts by order:",miss)
print("all elements accounted for:",sum(counts.values()))
print("norm-one orbits:",sum(f*v for (o,f),v in counts.items())/G)
print("D, delta, 325D-89|G|:",D,Fraction(D,G),325*D-89*G)
```
