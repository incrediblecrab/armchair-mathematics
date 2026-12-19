```python
import itertools, tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="egz96_"))
src = r'''
import itertools
import numpy as np
from collections import Counter

A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]], dtype=np.int16)
V = np.array([-1,1,1,1,-2], dtype=np.int16)
H = np.array([[(i >> j) & 1 for j in range(5)] for i in range(32)], dtype=np.int16)
one = [1,2,4,8,16]
def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):
                yield (i,)+tail
margins = []
for t in range(16):
    v = t*V % 16
    margins.extend(v + 16*np.array(z) for z in comps((96-int(v.sum()))//16,5))
U = np.array(margins, dtype=np.int16)
assert len(set(map(tuple,U))) == len(U)
assert np.all(U.sum(1)==96) and np.all(U@A % 16 == 0)
T = U @ H.T

def rect(x):
    return H @ x @ H.T

def draw(rng, p, stress=False):
    # S is the actual support, P the quarter-cap support.
    ix = rng.choice(25,17,replace=False)
    if stress:
        bias = rng.normal(size=5)[:,None]+rng.normal(size=5)[None,:]
        ix = np.argsort((bias + rng.normal(size=(5,5))).ravel())[-17:]
        rng.shuffle(ix)
    S = np.zeros(25,dtype=np.int16); S[ix] = 1
    B = np.zeros(25,dtype=np.int16); B[ix[:p]] = 1
    adds = np.repeat(ix[:p],2)
    if stress:
        w = (rng.normal(size=5)[:,None]+rng.normal(size=5)[None,:]).ravel()
        add = adds[np.argsort(w[adds]+rng.normal(size=len(adds)))[-(35-p):]]
    else:
        add = rng.choice(adds,35-p,replace=False)
    np.add.at(B,add,1)
    D = np.zeros(25,dtype=np.int16)
    np.add.at(D,rng.choice(np.repeat(ix,2+(B[ix]>0).astype(int)),5,replace=False),1)
    S,B,D = (x.reshape(5,5) for x in (S,B,D))
    M = 4*B+3*S-D
    assert (M>0).sum()==17 and M.min()>=0 and M.max()<=15
    assert M.sum()==186 and (M//4).sum()==35 and (M>=4).sum()==p
    return S,B,M

def lower(S,lo,hi):
    # Guaranteed rectangle capacities, simultaneously valid for all completions.
    # B has total 35; the total deficit from residues 3 on S is exactly 5.
    h, l, u = rect(S),rect(lo),rect(hi)
    return np.maximum(h, 4*np.maximum(l,35-hi.sum()+u)+3*h
                      -np.minimum(5,rect(2*S+(hi>0))))

def cut_ok(L, pair):
    r,c = pair
    return bool(np.all(T[r,:,None]+T[c,None,:] <= 96+L))

def find(L, targetR, targetC):
    # With a true capacity matrix this is necessary and sufficient by integral
    # max-flow. With rectangle lower bounds, success certifies an entire box.
    ri = np.flatnonzero(np.all(U<=L[one,31],axis=1))
    ci = np.flatnonzero(np.all(U<=L[31,one],axis=1))
    if not len(ri) or not len(ci): return None
    ri = ri[np.argsort(((U[ri]-targetR)**2).sum(1),kind="stable")]
    ci = ci[np.argsort(((U[ci]-targetC)**2).sum(1),kind="stable")]
    TC = T[ci]
    for r in ri:
        bounds = (96+L-T[r,:,None]).min(axis=0)
        js = np.flatnonzero(np.all(TC<=bounds,axis=1))
        if len(js):
            pair = int(r),int(ci[js[0]])
            assert cut_ok(L,pair)
            return pair
    return None

def learn(pool, bank):
    # Each successful pair adds its entire blocking-cut disjunction to the
    # surviving pool, not just a no-good for the selected matrix.
    n0=len(pool)
    covered=[]
    for r,c in bank:
        if not len(pool): break
        use=np.all(pool >= T[r,:,None]+T[c,None,:]-96,axis=(1,2))
        pool=pool[~use]
    nold=n0-len(pool)
    while len(pool):
        L=pool[0]
        pair=find(L,L[one,31]*(96/186),L[31,one]*(96/186))
        if pair is None: return bank,nold,covered,L
        r,c=pair
        use=np.all(pool >= T[r,:,None]+T[c,None,:]-96,axis=(1,2))
        assert use[0]
        covered.append(int(use.sum())); bank.append(pair); pool=pool[~use]
    return bank,nold,covered,None
'''
(work/"search96.py").write_text(src)
sys.path.insert(0,str(work))
from search96 import *
print("workspace",work,"admissible single margins",len(U),flush=True)
rng=np.random.default_rng(20261202)
bank=[]
for phase in range(2):
    pool=[]
    robust=Counter()
    for i in range(1800):
        p=15+i%3
        S,B,M=draw(rng,p,stress=bool((i//3)%2))
        pool.append(rect(M))
        if i<600:
            # Forget all remainders and forget whether a cap >=8 is >=12.
            lo=np.minimum(B,2); hi=np.where(lo==2,3,lo).astype(np.int16)
            L=lower(S,lo,hi)
            assert np.all(L<=pool[-1])
            f=find(L,M.sum(1)*(96/186),M.sum(0)*(96/186))
            robust[p,"coarse",f is not None]+=1
            if f is None:
                L=lower(S,B,B)
                f=find(L,M.sum(1)*(96/186),M.sum(0)*(96/186))
                robust[p,"fixed B",f is not None]+=1
    bank,nold,cover,fail=learn(np.stack(pool),bank)
    print("phase",phase,"matrices",len(pool),"covered by prior bank",nold,
          "new pairs",len(cover),"bank size",len(bank),"new-pair removal counts",cover,
          "survivor",None if fail is None else fail[np.ix_(one,one)].tolist(),flush=True)
    print("robust box counts",sorted(robust.items()),flush=True)
    if fail is not None: break
np.save(work/"bank.npy",np.array(bank,dtype=np.int16))
```
