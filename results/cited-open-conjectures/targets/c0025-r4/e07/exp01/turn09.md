```python
from fractions import Fraction
from itertools import permutations
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

N = 3265920
p = 3**np.arange(6, dtype=np.int64)
b = 729**np.arange(6, dtype=np.int64)
V = (np.arange(729)[:, None] // p % 3).astype(np.int16)
neg = ((-V % 3) @ p).astype(np.int16)
I = np.eye(6, dtype=np.int16)
B = np.column_stack((I, -np.ones(6, dtype=np.int16))) % 3
J = B @ B.T % 3
Ji = (2*I-J) % 3

def pack(R):
    return np.where((R[..., 0] > neg[R[..., 0]])[..., None], neg[R], R) @ b

def unpack(K):
    return (np.asarray(K)[..., None] // b % 729).astype(np.int16)

def mat(K):
    return V[unpack(K)]

def key(M):
    return pack((M % 3) @ p)

def right(k):
    return ((V @ mat(k) % 3) @ p).astype(np.int16)

def inv(M):
    return J @ M.T @ Ji % 3

def refl(Y, r):
    return (Y + ((Y @ r)*int(r @ r) % 3)[:, None]*r) % 3

w, v = (np.array(z, dtype=np.int16) for z in ([1,2,0,0,0,0,0], [1,1,1,1,2,0,0]))
gs = list(map(int, (key(B[:, [1,2,3,4,5,6]]), key(B[:, [1,2,0,3,4,5]]),
                    key(refl(refl(B, w), v)[:, :6]))))
ident = int(key(I))

def closure(gg):
    rt = [right(k) for k in gg]
    front = seen = np.array([ident], dtype=np.int64)
    while len(front):
        R = unpack(front)
        u = np.unique(np.concatenate([pack(t[R]) for t in rt]))
        front = np.setdiff1d(u, seen, assume_unique=True)
        seen = np.union1d(seen, front)
    return seen

keys = closure(gs)
assert len(keys) == N
def locate(K):
    j = np.searchsorted(keys, K)
    assert np.array_equal(keys[j], K)
    return j

# Construct both parabolics as stabilizers, not just groups of the right order.
X = V @ B % 3
pts = np.flatnonzero((np.arange(729) < neg) & ((X*X).sum(1) % 3 == 0))
x = V[pts[0]]
y = V[next(z for z in pts[1:] if x @ J @ V[z] % 3 == 0)]
def span(vectors):
    s = np.zeros(729, dtype=bool)
    s[0] = True
    for z in vectors:
        A = V[s]
        for j in (1, 2):
            s[((A+j*z) % 3) @ p] = True
    return s
L, U = span([x]), span([x, y])
assert (L.sum(), U.sum()) == (3, 9)
pieces = [[], []]
for z in np.array_split(keys, 128):
    M = mat(z)
    X1, X2 = (u @ M % 3 @ p for u in (x, y))
    pieces[0].append(z[L[X1]])
    pieces[1].append(z[U[X1] & U[X2]])
def generators(H):
    gg, s = [], np.array([ident], dtype=np.int64)
    while len(s) < len(H):
        gg.append(int(np.setdiff1d(H, s, assume_unique=True)[0]))
        s = closure(gg)
    assert np.array_equal(s, H)
    return gg

P1, P2 = (np.concatenate(u) for u in pieces)
assert (len(P1), len(P2)) == (29160, 11664)
a, c = 50039174184864228, 83469891319922988
rows = [
    ("singular 1-space", generators(P1), 112),
    ("PSp4(3) I", [a,1195454067862651], 126),
    ("PSp4(3) II", [a,50031966406239495], 126),
    ("L3(4) I", [c,302027981914503], 162),
    ("L3(4) II", [c,404732221345485], 162),
    ("singular 2-space", generators(P2), 280),
    ("U3(3)", [c,725773950571519], 540),
    ("frame I", [a,53004847036658914], 567),
    ("frame II", [a,53353215539555231], 567),
    ("A7 I", [c,206748885899556], 1296),
    ("A7 II", [c,1593009488653660], 1296),
    ("A7 III", [c,2339739997422209], 1296),
    ("A7 IV", [c,6057807696923393], 1296),
    ("involution centralizer", [640600554071317,640785323106423,
                                680948180477821,1035487174955281], 2835),
]
powers = set()
g = I.copy()
for _ in range(5):
    powers.add(int(key(g)))
    g = g @ mat(a) % 3
normal = []
for pi in permutations(range(7)):
    if sum(pi[i] > pi[j] for i in range(7) for j in range(i+1, 7)) % 2:
        continue
    g = B[:, pi[:6]]
    if int(key(inv(g) @ mat(a) @ g)) in powers:
        normal.append(int(key(g)))
assert len(normal) == 20
for tag, t in (("M10 I",13994581909828467), ("M10 II",14728524584598702)):
    S = closure([a,t])
    assert len(S) == 360
    rows.append((tag, [a,t,next(g for g in normal if g not in S)], 4536))

reps = [50054432356593028,2467351071268362,16630614584489070,33384770672472837,
        22102791104213734,98709214496552184,10125211798124413,32018312096308481,
        105307919560018391,76628063097758057,84250498627310325,108400530370453084,
        145015637888969404,56686793024801152,78692213312918407,63350767412318317,
        4066679737675779,56654808420506194,76027104760828786,116202226162977189]
sizes = np.array([1,653184,408240,34020,2835,466560,466560,90720,3360,120960,
                  120960,560,40320,120960,120960,272160,45360,204120,90720,3360])
assert sizes.sum() == N
marks = []
for tag, gg, n in rows:
    H = closure(gg)
    assert len(H)*n == N
    R = unpack(H)
    coset = np.full(N, -1, dtype=np.int16)
    transversal = []
    cursor = 0
    for i in range(n):
        if i:
            while coset[cursor] >= 0:
                cursor += 1
            g = int(keys[cursor])
        else:
            g = ident
        transversal.append(g)
        indices = locate(pack(right(g)[R]))
        assert (coset[indices] == -1).all()
        coset[indices] = i
    assert (coset >= 0).all()
    tr = unpack(transversal)
    def action(k):
        return coset[locate(pack(right(k)[tr]))]
    indices = np.arange(n)
    fix = np.array([(action(k) == indices).sum() for k in reps])
    assert fix[0] == n and fix @ sizes == N
    D = int(sizes[fix == 0].sum())
    # One non-base point per H-orbit suffices for testing minimal blocks.
    PG = PermutationGroup([Permutation(action(k).tolist()) for k in gs])
    assert PG.is_transitive()
    hperms = [action(k) for k in gg]
    graph = coo_matrix((np.ones(n*len(gg), dtype=bool),
                        (np.tile(indices, len(gg)), np.concatenate(hperms))), shape=(n,n))
    rank, lab = connected_components(graph, directed=False)
    for j in np.unique(lab, return_index=True)[1]:
        if j != 0:
            block = PG.minimal_block([0,int(j)])
            assert block is not False and len(set(block)) == 1
    # Fixed cosets distinguish embeddings even when permutation characters coincide.
    mr = []
    for _, gen, degree in rows:
        mr.append(int(np.logical_and.reduce([action(k) == indices for k in gen]).sum())
                  if degree % n == 0 else 0)
    marks.append(mr)
    print(tag, "degree", n, "rank", rank, "primitive", True, "D", D,
          "delta", Fraction(D,N), "missed", np.flatnonzero(fix == 0).tolist(), flush=True)
assert np.array_equal(marks, np.eye(len(rows), dtype=int))
print("All 16 right-coset actions primitive, maximal-class marks matrix = I_16.", flush=True)
```
