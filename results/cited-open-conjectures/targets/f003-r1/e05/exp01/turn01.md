```python
from collections import Counter
from itertools import product
from math import gcd, lcm, isqrt
import numpy as np

def scan(p, e, modulus):
    q = p**e
    n = q + 1
    I = np.arange(n, dtype=np.int32)
    digits = [tuple(x // p**i % p for i in range(e)) for x in range(q)]
    def enc(v):
        return sum((c % p) * p**i for i, c in enumerate(v))
    add = np.array([[enc([a+b for a,b in zip(x,y)]) for y in digits]
                    for x in digits], dtype=np.int32)
    neg = np.array([enc([-a for a in x]) for x in digits])
    def mult(x,y):
        v = [0]*(2*e-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                v[i+j] += a*b
        for k in range(2*e-2,e-1,-1):
            for j,c in enumerate(modulus):
                v[k-e+j] -= v[k]*c
        return enc(v[:e])
    mul = np.array([[mult(x,y) for y in digits] for x in digits], dtype=np.int32)
    inv = np.zeros(q, dtype=np.int32)
    for x in range(1,q):
        (inv[x],) = np.flatnonzero(mul[x] == 1)
    square = np.zeros(q, dtype=bool)
    square[mul[np.arange(1,q), np.arange(1,q)]] = True

    mats = np.array([(1,b,c,d) for b,c,d in product(range(q),repeat=3)]
                    + [(0,1,c,d) for c in range(1,q) for d in range(q)],
                    dtype=np.int32)
    a,b,c,d = mats.T
    det = add[mul[a,d],neg[mul[b,c]]]
    mats,det = mats[det!=0],det[det!=0]
    a,b,c,d = mats.T
    G = np.empty((len(mats),n),dtype=np.int32)
    for x in range(q):
        den = add[mul[c,x],d]
        G[:,x] = np.where(den, mul[add[mul[a,x],b],inv[den]], q)
    G[:,q] = np.where(c,mul[a,inv[c]],q)
    tid = np.flatnonzero(square[det])
    T = G[tid]
    Ti = np.argsort(T,axis=1)
    assert len(G)==q*(q*q-1) and len(T)==len(G)//gcd(2,q-1)

    def key(P):
        return (P[...,q]*n + P[...,0])*n + P[...,1]
    lookup = np.full(n**3,-1,dtype=np.int32)
    lookup[key(G)] = np.arange(len(G))
    assert len(np.unique(key(G)))==len(G)
    def conj(P,x,Pi):
        return np.take_along_axis(P[:,x],Pi,axis=1)
    def order(x):
        seen = set()
        o = 1
        for i in range(n):
            if i in seen: continue
            j,k = i,0
            while j not in seen:
                seen.add(j)
                j = int(x[j])
                k += 1
            o = lcm(o,k)
        return o

    frob = I.copy()
    for x in range(q):
        y = 1
        for _ in range(p):
            y = mul[y,x]
        frob[x] = y
    F = I.copy()
    counts = Counter()
    silent_profiles = Counter()
    examples = {}
    for s in range(e):
        f = e//gcd(e,s)
        seen = np.zeros(len(G),dtype=bool)
        for j in range(len(G)):
            if seen[j]: continue
            alpha = G[j,F]
            allC = conj(T,alpha,Ti)
            ids = lookup[key(allC)]
            reps,first = np.unique(ids,return_index=True)
            assert reps[0]>=0 and not np.any(seen[reps])
            seen[reps] = True
            o = order(alpha)
            if o<4 or all(o%r for r in range(2,isqrt(o)+1)): continue
            af = I.copy()
            for _ in range(f):
                af = alpha[af]
            k = int(np.sum(af==I))
            typ = {0:"nonsplit",1:"unipotent",2:"split",n:"identity"}[k]
            fixedT = np.flatnonzero(ids==j)
            CT = T[fixedT]
            todo = set(range(n))
            orbs = []
            while todo:
                x = min(todo)
                orb = set()
                while x not in orb:
                    orb.update(map(int,CT[:,x]))
                    x = int(alpha[x])
                todo.difference_update(orb)
                orbs.append(tuple(sorted(orb)))
            lens = tuple(sorted(map(len,orbs)))
            fix = int(np.sum(alpha==I))
            silent = fix==1 or len(orbs)==1
            C = allC[first]
            row = conj(C,alpha,np.argsort(C,axis=1))
            image = len(np.unique(key(row)))
            status = "latin" if image==len(C) else "collision"
            counts[typ,"silent" if silent else "detected",status] += 1
            if not silent:
                assert status=="collision"
                continue
            silent_profiles[f,typ,o,fix,lens,len(C),image] += 1
            if status=="latin":
                print("LATIN SURVIVOR",q,s,mats[j].tolist(),len(C),flush=True)
                continue
            # Search the actual twisted difference set, retaining its preimages.
            D = allC[:,np.argsort(alpha)]
            pre = np.full(n**3,-1,dtype=np.int32)
            pre[key(D)] = np.arange(len(T))
            for hi in fixedT:
                h = T[hi]
                if np.array_equal(h,I): continue
                bhb = conj(T,h,Ti)
                hits = np.flatnonzero(pre[key(bhb)]>=0)
                if not len(hits): continue
                bi = int(hits[0])
                ai = int(pre[key(bhb[bi])])
                assert np.array_equal(D[ai],bhb[bi])
                assert np.array_equal(h[alpha],alpha[h])
                label = (typ,f)
                if label not in examples:
                    examples[label] = (s,o,mats[j].tolist(),mats[tid[ai]].tolist(),
                                       mats[tid[bi]].tolist(),mats[tid[hi]].tolist(),
                                       orbs,len(C),image)
                break
            else:
                raise AssertionError("row collision but no difference-set certificate")
        F = frob[F]
    print("q =",q,"modulus low coefficients =",modulus,
          "T-class counts =",dict(sorted(counts.items())),flush=True)
    for profile,m in sorted(silent_profiles.items()):
        print("  (f,type,order,fix,H-orbit sizes,class size,row image), multiplicity:",
              profile,m)
    for lab,ex in sorted(examples.items()):
        print("  certificate (s,order,M_alpha,a,b,h,H-orbits,class size,row image):",ex)
    print(flush=True)

for args in [(2,2,[1,1]),(5,1,[0]),(7,1,[0]),(2,3,[1,1,0]),
             (3,2,[1,0]),(11,1,[0]),(13,1,[0]),(2,4,[1,1,0,0]),
             (17,1,[0]),(19,1,[0]),(23,1,[0]),(5,2,[2,0]),
             (3,3,[1,2,0]),(2,5,[1,0,1,0,0])]:
    scan(*args)
```
