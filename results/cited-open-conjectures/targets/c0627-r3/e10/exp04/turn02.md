```python
import numpy as np
from itertools import product

def digits(x, d):
    return ((np.asarray(x)[..., None] // (3**np.arange(d))) % 3).astype(np.int16)

def graph_test(extra, singles, line_limit):
    # Project away BOTH arbitrary heights. Two rows always kill a nonzero
    # vector of a 3-space. Seek all 13 directions with a legal orientation.
    P = np.array(list(product(range(2), repeat=4)), dtype=np.int16)
    if extra:
        P = np.vstack((P, P[0]))
    n = len(P)
    A = np.vstack((np.ones(n, dtype=np.int16), P.T))
    piv = []
    for j in range(n):
        i = len(piv)
        nz = np.flatnonzero(A[i:,j])
        if not len(nz): continue
        t = i+nz[0]
        A[[i,t]] = A[[t,i]]
        A[i] = A[i]*A[i,j] % 3
        v = A[:,j].copy()
        v[i] = 0
        A = (A-v[:,None]*A[i]) % 3
        piv.append(j)
    free = sorted(set(range(n))-set(piv))
    d = len(free)
    B = np.zeros((d,n), dtype=np.int16)
    B[:,free] = np.eye(d, dtype=np.int16)
    B[:,piv] = -A[:len(piv),free].T % 3
    enc = 3**np.arange(d)
    ids = np.arange(3**d, dtype=np.int32)
    V = digits(ids,d)
    U = V @ B % 3
    neg = ((-V % 3) @ enc).astype(np.int32)
    legal_length = (U.sum(axis=1) == 21)
    # Componentwise F3 addition, using two blocks of at most six trits.
    split = 729
    t = digits(np.arange(split),6)
    tab = (((t[:,None,:]+t[None,:,:])%3) @ (3**np.arange(6))).astype(np.int32)
    def add(x,y):
        return tab[x%split,y%split]+split*tab[x//split,y//split]
    completed = []
    for s in singles:
        legal = legal_length & (U[:,s] <= 1)
        good = legal | legal[neg]
        pool = ids[good]
        rng = np.random.default_rng(4130+100*extra+s)
        done = False
        for it in range(line_limit):
            while True:
                a = rng.choice(pool)
                b = rng.choice(pool, size=384)
                z, w = add(a,b), add(neg[a],b)
                idx = np.flatnonzero(good[z] & good[w])
                if len(idx):
                    j = idx[0]
                    b,z,w = b[j],z[j],w[j]
                    break
            cands = pool
            for x in (a,b,z,w):
                cands = cands[good[add(cands,x)] & good[add(cands,neg[x])]]
                if not len(cands): break
            if not len(cands): continue
            c = cands[0]
            basis = U[[a,b,c]]
            assert np.all((basis @ P) % 3 == 0) and np.all(basis.sum(axis=1)%3 == 0)
            signs, bounds = [], []
            for co in product(range(3), repeat=3):
                if next((k for k in co if k),0) != 1: continue
                u = np.array(co) @ basis % 3
                choices = [(sign, 2**int(np.sum(v==1)-(v[s]==1)))
                           for sign,v in ((1,u),(2,(-u)%3))
                           if sum(v)==21 and v[s]<=1]
                assert choices
                signs.append(str(choices[0][0]))
                bounds.append(sum(w for _,w in choices))
            assert len(signs)==13
            print("extra",extra,"singleton",s,"tested lines",it+1,
                  "basis",[''.join(map(str,row)) for row in basis],
                  "orientations",''.join(signs),"indexed lower bound",min(bounds),flush=True)
            done = True
            break
        if not done:
            print("extra",extra,"singleton",s,"no certificate in",line_limit,"lines",flush=True)
        completed.append(done)
    return all(completed)

# At 16 distinct cube sites a single singleton can be put at 0000 by
# reflections. Any success here works after adding either one or two terms.
if not graph_test(False, [0], 350):
    # With a repeated fibre at 0000, singleton orbits are the repeated fibre
    # and Hamming weights 1 through 4 at the remaining sites.
    graph_test(True, [0,1,3,7,15], 1200)
```
