```python
from pathlib import Path
from collections import Counter
import itertools
import numpy as np

N = 3265920
p3 = 3**np.arange(6, dtype=np.int64)
p729 = 729**np.arange(6, dtype=np.int64)
V = ((np.arange(729)[:,None] // p3) % 3).astype(np.int16)
neg = (-V % 3) @ p3
I = np.eye(6, dtype=np.int16)
B = np.column_stack((I,-np.ones(6,dtype=np.int16))) % 3

def pack(R):
    R = np.asarray(R)
    return np.where((R[...,0] > neg[R[...,0]])[...,None], neg[R], R) @ p729
def unpack(k):
    return ((np.asarray(k)[...,None] // p729) % 729).astype(np.int16)
def key(M):
    return int(pack((M % 3) @ p3))
def inv(M):
    A = np.column_stack((M,I)) % 3
    for j in range(6):
        i = j + int(np.flatnonzero(A[j:,j])[0])
        A[[i,j]] = A[[j,i]]
        A[j] = A[j]*A[j,j] % 3
        v = A[:,j].copy()
        v[j] = 0
        A = (A-v[:,None]*A[j]) % 3
    return A[:,6:]
def readmat(k):
    return V[unpack(k)]

f = next(Path(".").glob("u43-*/classes.npz"), None)
if f is None:
    print("No persistent class archive; reconstructing the involution orbit from its printed seed.", flush=True)
    import tempfile
    work = Path(tempfile.mkdtemp(prefix="u43-",dir="."))
    w = np.array([1,2,0,0,0,0,0], dtype=np.int16)
    v = np.array([1,1,1,1,2,0,0], dtype=np.int16)
    def refl(Y,r):
        return (Y+((Y@r)*int(r@r)%3)[:,None]*r) % 3
    gens = [B[:,[1,2,3,4,5,6]],B[:,[1,2,0,3,4,5]],refl(refl(B,w),v)[:,:6]]
    def conjkeys(X,g):
        return pack((((inv(g) @ readmat(X)) % 3 @ g) % 3) @ p3)
    front = seen = np.array([22102791104213734],dtype=np.int64)
    while len(front):
        u = np.unique(np.concatenate([conjkeys(front,g) for g in gens]))
        front = np.setdiff1d(u,seen,assume_unique=True)
        seen = np.union1d(seen,front)
    T = seen
    labels = None
else:
    work = f.parent
    data = np.load(f)
    keys,labels,sizes,orders = (data[s] for s in ("keys","labels","sizes","orders"))
    T = keys[labels == np.flatnonzero(orders==2)[0]]
assert len(T)==2835
TM = readmat(T)
idkey = key(I)

def right(g):
    return ((V @ g % 3) @ p3).astype(np.int16)
def closure(a,t,cap=29160):
    ar,tr = right(a),right(t)
    front = seen = np.array([idkey],dtype=np.int64)
    while len(front):
        R = unpack(front)
        u = np.unique(np.concatenate([pack(ar[R]),pack(tr[R])]))
        front = np.setdiff1d(u,seen,assume_unique=True)
        if len(seen)+len(front)>cap:
            return None
        seen = np.union1d(seen,front)
    return seen

evens = []
for pi in itertools.permutations(range(7)):
    if sum(pi[i]>pi[j] for i in range(7) for j in range(i+1,7))%2==0:
        evens.append(B[:,pi[:6]])
assert len(evens)==2520
assert N==2**7*3**6*5*7

for r in (7,5):
    cyc = list(range(1,r))+[0]+list(range(r,7))
    a = B[:,cyc[:6]]
    powers = set()
    q = I.copy()
    for _ in range(r):
        powers.add(key(q))
        q = q@a % 3
    assert len(powers)==r and key(q)==idkey
    norms = [g for g in evens if key(inv(g)@a%3@g) in powers]
    assert len(norms)==(21 if r==7 else 20)
    nperms = []
    for g in norms:
        u = pack((((inv(g) @ TM) % 3 @ g) % 3) @ p3)
        p = np.searchsorted(T,u)
        assert np.array_equal(T[p],u)
        nperms.append(p)
    nperms = np.array(nperms)
    ts = np.flatnonzero(nperms.min(axis=0)==np.arange(len(T)))
    tally = Counter()
    subgroups = {}
    print("prime",r,"involution orbits under full Sylow normalizer",len(ts),flush=True)
    for ti in ts:
        S = closure(a,TM[ti])
        if S is None:
            tally["above cap"]+=1
            continue
        tally[len(S)]+=1
        ins = np.intersect1d(T,S,assume_unique=True)
        inds = np.searchsorted(T,ins)
        transforms = np.sort(nperms[:,inds],axis=1)
        sig = min(row.astype("<u2").tobytes() for row in transforms)
        if sig in subgroups:
            continue
        # S=<P,S intersect 2A>. Thus these normalizer tests are exact.
        good = np.flatnonzero(np.all(transforms==inds,axis=1))
        ns = np.unique(np.concatenate([pack(right(norms[j])[unpack(S)]) for j in good]))
        expected = len(S)*len(good)//sum(key(norms[j]) in set0 for set0 in [set(S.tolist())] for j in good)
        assert len(ns)==expected and N%len(ns)==0
        ix = len(subgroups)
        subgroups[sig] = ix
        if len(ns)>=360:
            np.savez(work/f"p{r}-sub{ix}.npz", S=S, H=ns, p=key(a), t=int(T[ti]),
                     extra=np.array([key(norms[j]) for j in good],dtype=np.int64))
            if labels is not None:
                pos = np.searchsorted(keys,ns)
                assert np.array_equal(keys[pos],ns)
                hit = set(map(int,labels[pos]))
                missed = sorted(set(range(len(sizes)))-hit)
                D = int(sizes[missed].sum())
                print("p",r,"sub",ix,"|S|",len(S),"|NG(S)|",len(ns),
                      "degree",N//len(ns),"D",D,"missed",missed,flush=True)
            else:
                print("p",r,"sub",ix,"|S|",len(S),"|NG(S)|",len(ns),
                      "seed keys",key(a),int(T[ti]),flush=True)
    print("p",r,"pair-orbit tally",tally,"distinct subgroup classes below cap",len(subgroups),flush=True)
print("workspace",work,flush=True)
```
