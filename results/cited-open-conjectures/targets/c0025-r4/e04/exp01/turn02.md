```python
import tempfile
from pathlib import Path
import sys

work = Path(tempfile.mkdtemp(prefix="tits_exact_"))
print("Work directory:", work, flush=True)
(work / "tits.py").write_text(r'''
import numpy as np
from pathlib import Path
from functools import lru_cache
from math import gcd
here = Path(__file__).parent
N = 17971200
n = 1755
I = np.arange(n, dtype=np.uint16)
rng = np.random.default_rng(349278)

def inv(p):
    q = np.empty_like(p)
    q[p] = I
    return q

def power(p, e):
    if e < 0:
        return power(inv(p), -e)
    q = I
    while e:
        if e & 1:
            q = q[p]
        p = p[p]
        e >>= 1
    return q

def make_outer():
    text = [
      "3 2 4 28 650 20 440 880 2008100 600 400 800 11000 a6000 84000 8000 10000 a0000 140000 80000 100000 200000 c00000 800000 1008000 2000000",
      "1 16 1c 18 10 160 1c0 180 100 200 1002c00 1003800 3000 2000 4000 58000 70000 60000 40000 580000 700000 600000 400000 800000 1000000 2001000",
      "2 1 4 20 400 8 200 800 8000 40 10 80 10000 80000 20000 100 1000 4000 100000 2000 40000 200000 800000 400000 3000000 2000000",
      "1 10 8 4 2 100 80 40 20 200 2000 1000 800 400 4000 40000 20000 10000 8000 400000 200000 100000 80000 800000 1000000 2000000"]
    mats = [[int(a,16) for a in s.split()] for s in text]
    def act(m,v):
        u = 0
        while v:
            b = v & -v
            u ^= m[b.bit_length()-1]
            v ^= b
        return u
    orb = [8388608]
    d = {orb[0]:0}
    out = [[] for _ in mats]
    for v in orb:
        for i,m in enumerate(mats):
            w = act(m,v)
            if w not in d:
                d[w] = len(orb)
                orb.append(w)
            out[i].append(d[w])
    assert len(orb) == n
    return np.array(out, dtype=I.dtype)

def transversal(gens):
    t = [None]*n
    t[0] = I
    orb = [0]
    for v in orb:
        for a in gens:
            w = a[v]
            if t[w] is None:
                t[w] = a[t[v]]
                orb.append(w)
    assert len(orb) == n
    return np.array(t)

def closure_bytes(gens, cap):
    L = [I.tobytes()]
    S = {L[0]}
    for z in L:
        h = np.frombuffer(z, dtype=I.dtype)
        for a in gens:
            u = a[h].tobytes()
            if u not in S:
                S.add(u)
                L.append(u)
                if len(L) > cap:
                    raise ValueError("subgroup size exceeds cap")
    return L,S

def setup():
    outer = make_outer()
    com = [a[b[inv(a)[inv(b)]]] for i,a in enumerate(outer) for b in outer[:i]]
    pool = com + [a[c[inv(a)]] for a in outer for c in com]
    def word():
        p = I
        for j in rng.integers(len(pool),size=30):
            p = p[pool[j]]
        return p
    gens = np.array([word() for _ in range(4)])
    t = transversal(gens)
    u = np.array([inv(a) for a in t])
    hgens = []
    L,S = closure_bytes([], 10240)
    for v in range(n):
        for a in gens:
            h = u[a[v]][a[t[v]]]
            if h.tobytes() not in S:
                hgens.append(h)
                L,S = closure_bytes(hgens, 10240)
        if len(L) == 10240:
            break
    assert len(L)*n == N
    del S
    P = np.frombuffer(b"".join(L), dtype=I.dtype).reshape(-1,n)
    del L
    base = [0]
    sub = P
    while len(sub)>1:
        b = int(np.argmin(np.sum(sub==I,axis=0)))
        base.append(b)
        sub = sub[sub[:,b]==b]
    np.savez(here/"group.npz",outer=outer,gens=gens,t=t,u=u,P=P,
             hgens=np.array(hgens),base=base)
    print("G generated inside the derived group; orbit",n,"stabilizer",len(P),
          "order",len(P)*n,"base",base,flush=True)

def load():
    global outer,gens,T,U,P,hgens,base
    with np.load(here/"group.npz") as f:
        outer,gens,T,U,P,hgens,base = (f[k] for k in ("outer","gens","t","u","P","hgens","base"))
    hsort.cache_clear()

@lru_cache(maxsize=40)
def hsort(v):
    col = P[:,v]
    ix = np.argsort(col)
    cuts = np.searchsorted(col[ix], np.arange(n+1))
    return ix,cuts

def conjugators(x,y):
    # Every candidate is uniquely T[w] P[h]. Test gx=yg on a base.
    assert not np.array_equal(x,I)
    ix,cuts = hsort(int(x[0]))
    wanted = U[I,y]
    counts = cuts[wanted+1]-cuts[wanted]
    ws = np.repeat(I,counts)
    hs = np.concatenate([ix[cuts[z]:cuts[z+1]] for z in wanted[counts!=0]]) if ws.size else np.empty(0,dtype=int)
    for b in base[1:]:
        ok = T[ws,P[hs,x[b]]] == y[T[ws,P[hs,b]]]
        ws,hs = ws[ok],hs[ok]
    return ws,hs

def elemorder(p):
    s = base.copy()
    for k in range(1,65):
        s = p[s]
        if np.array_equal(s,base):
            return k
    raise ValueError("unexpected order")

def signature(p):
    e = elemorder(p)
    return (e,)+tuple(int(np.count_nonzero(power(p,j)==I))
                       for j in range(1,e) if e%j==0)

def uniform():
    return T[rng.integers(n)][P[rng.integers(len(P))]]

def ambient_classes():
    reps = [I]
    C = [N]
    sigs = [signature(I)]
    mass = 1
    for step in range(1,15001):
        x = uniform()
        e = elemorder(x)
        for k in range(1,e):
            if k!=1 and e%k:
                continue
            y = power(x,k)
            sig = signature(y)
            if any(sig==s and len(conjugators(y,r)[0])
                   for s,r in zip(sigs,reps) if s[0]!=1):
                continue
            c = len(conjugators(y,y)[0])
            assert c>0 and N%c==0
            sigs.append(sig)
            C.append(c)
            reps.append(y)
            mass += N//c
            assert mass<=N
        if mass==N:
            break
    assert mass==N,(mass,N)
    order = sorted(range(len(C)),key=lambda i:(sigs[i],C[i]))
    R = np.array([reps[i] for i in order])
    C = np.array([C[i] for i in order])
    np.savez(here/"classes.npz", reps=R, centralizers=C)
    print("Complete class partition after",step,"uniform elements and their powers.")
    for i,(r,c) in enumerate(zip(R,C)):
        print(i, "signature",signature(r),"centralizer",c,"size",N//c)
    d = sum(N//int(c) for r,c in zip(R,C) if not np.any(r==I))
    assert d==7424000
    print("Point control from zero classes:",d)
''')
sys.path.insert(0,str(work))
import tits
tits.setup()
tits.load()
tits.ambient_classes()
```
