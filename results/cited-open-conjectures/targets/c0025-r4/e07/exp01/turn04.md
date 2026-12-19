```python
from collections import Counter
from fractions import Fraction
import numpy as np

N = 3265920
p3 = 3**np.arange(6, dtype=np.int64)
p729 = 729**np.arange(6, dtype=np.int64)
V = ((np.arange(729)[:,None] // p3) % 3).astype(np.int16)
neg = ((-V % 3) @ p3).astype(np.int16)
add = (((V[:,None]+V) % 3) @ p3).astype(np.int16)
I = np.eye(6,dtype=np.int16)
B = np.column_stack((I,-np.ones(6,dtype=np.int16))) % 3

def pack(R):
    return np.where((R[...,0] > neg[R[...,0]])[...,None],neg[R],R) @ p729
def unpack(k):
    return ((np.asarray(k)[...,None] // p729) % 729).astype(np.int16)
def key(M):
    return int(pack((M % 3) @ p3))
def mat(k):
    return V[unpack(k)]
def inv(M):
    A = np.column_stack((M,I)) % 3
    for j in range(6):
        i = j+int(np.flatnonzero(A[j:,j])[0])
        A[[i,j]] = A[[j,i]]
        A[j] = A[j]*A[j,j] % 3
        v = A[:,j].copy()
        v[j] = 0
        A = (A-v[:,None]*A[j]) % 3
    return A[:,6:]
def refl(Y,r):
    return (Y+((Y@r)*int(r@r)%3)[:,None]*r) % 3
w = np.array([1,2,0,0,0,0,0],dtype=np.int16)
v = np.array([1,1,1,1,2,0,0],dtype=np.int16)
G = [B[:,[1,2,3,4,5,6]],B[:,[1,2,0,3,4,5]],refl(refl(B,w),v)[:,:6]]

def right(M):
    return (((V@M)%3)@p3).astype(np.int16)
def conj(g):
    rt = right(g)
    terms = [list(zip(np.flatnonzero(row),row[row!=0])) for row in inv(g)]
    def step(rows):
        R = rt[rows]
        S = neg[R]
        out = np.empty_like(R)
        for i,ls in enumerate(terms):
            j,a = ls[0]
            x = (R if a==1 else S)[:,j]
            for j,a in ls[1:]:
                x = add[x,(R if a==1 else S)[:,j]]
            out[:,i] = x
        return pack(out)
    return step
def orbit(seed,ops):
    seen = front = np.array([seed],dtype=np.int64)
    while len(front):
        R = unpack(front)
        nxt = np.unique(np.concatenate([op(R) for op in ops]))
        front = np.setdiff1d(nxt,seen,assume_unique=True)
        seen = np.union1d(seen,front)
    return seen

reps = [50054432356593028,2467351071268362,16630614584489070,33384770672472837,
        22102791104213734,98709214496552184,10125211798124413,32018312096308481,
        105307919560018391,76628063097758057,84250498627310325,108400530370453084,
        145015637888969404,56686793024801152,78692213312918407,63350767412318317,
        4066679737675779,56654808420506194,76027104760828786,116202226162977189]
ops = [conj(g) for g in G]
C = [orbit(k,ops) for k in reps]
sizes = np.array([len(c) for c in C])
keys = np.concatenate(C)
labels = np.repeat(np.arange(len(C),dtype=np.uint8),sizes)
s = np.argsort(keys)
keys, labels = keys[s],labels[s]
assert len(keys)==N and np.all(keys[1:]>keys[:-1])
orders = []
for k in reps:
    M = mat(k)
    P = I.copy()
    for r in range(1,100):
        P = P@M%3
        if key(P)==key(I):
            orders.append(r)
            break
assert len(orders)==len(C)
print("ambient classes (index,order,size)",list(zip(range(len(C)),orders,sizes.tolist())),flush=True)

p7,p5 = 83469891319922988,50039174184864228
rows = [
    ("order 20160 / 1",p7,302027981914503,20160),("order 20160 / 2",p7,404732221345485,20160),
    ("order 6048",p7,725773950571519,6048),
    ("A7 / 1",p7,206748885899556,2520),("A7 / 2",p7,1593009488653660,2520),
    ("A7 / 3",p7,2339739997422209,2520),("A7 / 4",p7,6057807696923393,2520),
    ("order 25920 / 1",p5,1195454067862651,25920),("order 25920 / 2",p5,50031966406239495,25920),
    ("order 5760 / 1",p5,53004847036658914,5760),("order 5760 / 2",p5,53353215539555231,5760),
    ("order 4860 / 1",p5,8865041455310404,4860),("order 4860 / 2",p5,8899172758755682,4860),
]
def lookup(K):
    i = np.searchsorted(keys,K)
    assert np.array_equal(keys[i],K)
    return labels[i]
for name,a,b,h in rows:
    rt = [right(mat(g)) for g in [a,b]]
    H = orbit(key(I),[lambda R,t=t:pack(t[R]) for t in rt])
    assert len(H)==h
    counts = np.bincount(lookup(H),minlength=len(C))
    fix,m = np.divmod((N//h)*counts,sizes)
    assert not np.any(m) and fix@sizes==N
    missed = np.flatnonzero(fix==0)
    D = int(sizes[missed].sum())
    print(name,"degree",N//h,"D",D,"delta",Fraction(D,N),"325D-89N",325*D-89*N,
          "missed",missed.tolist(),"missed (order,size)",
          [(orders[i],int(sizes[i])) for i in missed],flush=True)

# For r=7 also resolve every small (7,2)-generated subgroup and check
# actual overgroup inclusion with the common Sylow 7 fixed.
import itertools
from collections import defaultdict
A = mat(p7)
P = set()
g = I.copy()
for _ in range(7):
    P.add(key(g))
    g = g@A%3
norm = []
for pi in itertools.permutations(range(7)):
    if sum(pi[i]>pi[j] for i in range(7) for j in range(i+1,7))%2:
        continue
    g = B[:,pi[:6]]
    if key(inv(g)@A%3@g) in P:
        norm.append(g)
assert len(norm)==21
# |C_G(P)|=7 and both order-7 classes contain powers of A: |N_G(P)|=21.
assert N//len(C[5])==7 and set(lookup(sorted(P)))=={0,5,6}
T = C[4]
Tperm = np.array([np.searchsorted(T,conj(g)(unpack(T))) for g in norm])
assert all(np.array_equal(np.sort(p),np.arange(len(T))) for p in Tperm)
cover = defaultdict(set)
for name,a,b,h in rows:
    if a!=p7:
        continue
    rt = [right(mat(g)) for g in (a,b)]
    H = orbit(key(I),[lambda R,t=t:pack(t[R]) for t in rt])
    inds = np.searchsorted(T,np.intersect1d(T,H,assume_unique=True))
    for j in np.unique(Tperm[:,inds]):
        cover[int(j)].add(name)
ts = np.flatnonzero(Tperm.min(axis=0)==np.arange(len(T)))
tally = Counter()
for i in ts:
    if int(i) in cover:
        continue
    r1,r2 = right(A),right(mat(T[i]))
    front = seen = np.array([key(I)],dtype=np.int64)
    while len(front) and len(seen)<=29160:
        R = unpack(front)
        u = np.unique(np.concatenate([pack(r1[R]),pack(r2[R])]))
        front = np.setdiff1d(u,seen,assume_unique=True)
        seen = np.union1d(seen,front)
    tally["above 29160" if len(front) else len(seen)]+=1
print("uncovered (7,involution) pair-orbits under N_G(7)",dict(tally),flush=True)
```
