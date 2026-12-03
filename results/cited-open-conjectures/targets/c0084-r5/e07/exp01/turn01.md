```python
import itertools
from collections import Counter, defaultdict
import numpy as np

# E8: 1-3-4-5-6-7-8, with 2 attached to 4.
A = 2*np.eye(8, dtype=np.int64)
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
rho = np.ones(8, dtype=np.int64)
J = tuple(range(1,8))

# Elements are represented faithfully by g*rho in Dynkin coordinates.
def s(b,i):
    return b - b[...,i,None]*A[i]

def act(w,b):
    for i in reversed(w):
        b = s(b,i)
    return b

def word(b):
    ans = []
    while np.any(b < 0):
        i = int(np.flatnonzero(b < 0)[0])
        ans.append(i)
        b = s(b,i)
    assert np.array_equal(b,rho)
    return tuple(ans)

def inv(b):
    return act(word(b)[::-1],rho)

def maximize(b,H):
    ops = []
    while True:
        i = next((i for i in H if b[i] > 0),None)
        if i is None:
            return b,ops
        ops.append(i)
        b = s(b,i)

roots = set(map(tuple,np.eye(8,dtype=np.int64)))
todo = list(roots)
while todo:
    a = np.array(todo.pop())
    for i,k in enumerate(A@a):
        v = a.copy()
        v[i] -= k
        key = tuple(v)
        if np.all(v >= 0) and key not in roots:
            roots.add(key)
            todo.append(key)
R = np.array(sorted(roots))
RA = R@A
assert len(R) == 120

def refl(b):
    return b - (R@b)[:,None]*RA

def length(b):
    return np.count_nonzero(b@R.T < 0,axis=-1)

# Greedy reduced-subword test, stripping from the left.
def below(B,w):
    B = np.atleast_2d(B).copy()
    for i in w:
        ix = B[:,i] < 0
        B[ix] = s(B[ix],i)
    return np.all(B == rho,axis=1)

def degree(b,w):
    return int(below(refl(b),w).sum())

def digits(w):
    return ''.join(str(int(i)+1) for i in w) or 'e'

def rootstr(a):
    return ''.join(map(str,map(int,a)))

def invlabels(prword):
    # Left reflection label AFTER inversion: (pr)^-1 t (pr).
    V = R.copy()
    for i in prword:
        V[:,i] -= V@A[i]
    V[V.sum(axis=1)<0] *= -1
    return V

def run():
    p,_ = maximize(rho,J)
    pw = word(p)
    prefix = tuple(int(c)-1 for c in "34562453413245676543245613452431")
    u = act(prefix,p)
    uw = prefix+pw
    H = tuple(map(int,np.flatnonzero(u<0)))
    L = int(length(u))
    assert len(uw) == L == 74 and len(pw) == 42
    T = np.flatnonzero(below(refl(p),uw))
    d = np.array([degree(y,uw) for y in refl(p)[T]])
    oldup = length(refl(p)[T]) > length(p)
    assert len(T) == L
    z = refl(p)[T[np.flatnonzero(oldup & (d>L))[0]]]
    zmax,_ = maximize(z,H)
    W,Z = inv(u),inv(zmax)
    Ww = word(W)
    assert below(Z,Ww)[0] and degree(Z,Ww)>L
    print("old seed: lengths",len(pw),L,"base degree",len(T),
          "upward degrees",dict(Counter(map(int,d[oldup]))),
          "D_L(u)",digits(H),flush=True)

    e1 = np.flatnonzero(np.all(R == np.eye(8,dtype=int)[0],axis=1))[0]
    old = int(np.flatnonzero(T==e1)[0])
    rs = {}
    for k in range(3):
        for r in itertools.product(J,repeat=k):
            rs.setdefault(tuple(act(r,rho)),r)
    stats = defaultdict(Counter)
    oldlost = Counter()
    unique = {}
    best = None
    for r in rs.values():
        pr = act(pw,act(r,rho))
        labs = invlabels(pw+r)[T]
        ys = refl(pr)[T]
        for mode in ('identity','maximum'):
            b,ops = (pr,[]) if mode=='identity' else maximize(pr,H)
            Y = ys.copy()
            for i in ops:
                Y = s(Y,i)
            K = tuple(i for i in H if b[i]<0)
            up = length(Y)>length(b)
            eligible = up & np.all(Y[:,list(K)]<0,axis=1)
            live = eligible & (d>L)
            n = int(live.sum())
            stats[len(r),mode][n] += 1
            oldlost[len(r),mode] += int(not live[old])
            bk = tuple(b)
            assert bk not in unique or unique[bk]==n
            unique[bk] = n
            if not r and mode=='identity':
                X = inv(b)
                direct = refl(X)
                byroot = {tuple(a):j for j,a in enumerate(R)}
                loc = [byroot[tuple(a)] for a in labs]
                assert set(loc)==set(np.flatnonzero(below(direct,Ww)))
                for j,k in enumerate(loc):
                    assert degree(direct[k],Ww)==d[j]
                    assert np.array_equal(inv(Y[j]),direct[k])
                print("inverted seed: K",digits(K),"base degree",degree(X,Ww),
                      "eligible upward degrees",dict(Counter(map(int,d[eligible]))))
                print("old s1 survivor: new left root",rootstr(labs[old]),
                      "degree",int(d[old]),"missing descents",
                      digits(i for i in K if Y[old,i]>0))
                grouped = defaultdict(list)
                for j in np.flatnonzero(up & (d>L)):
                    missing = tuple(i for i in K if Y[j,i]>0)
                    grouped[digits(missing)].append(rootstr(labs[j]))
                print("new positive left roots grouped by missing subset of K (e = none):",
                      dict(grouped),flush=True)
            if not live[old] and (best is None or n<best[0]):
                best = (n,digits(r),mode,digits(reversed(ops)),digits(K),
                        [(rootstr(R[T[j]]),rootstr(labs[j]),int(d[j]))
                         for j in np.flatnonzero(live)])
            if not n:
                X = inv(b)
                assert below(X,word(Z))[0] and below(Z,Ww)[0]
                dwx = degree(X,Ww)
                actual = []
                for a,y in zip(R,refl(X)):
                    if length(y)>length(X) and below(y,Ww)[0]:
                        if all(inv(y)[i]<0 for i in K):
                            actual.append((rootstr(a),degree(y,Ww)))
                assert dwx==L and all(v==L for _,v in actual)
                print("COUNTEREXAMPLE: reduced words X,Z,W",
                      *(digits(word(g)) for g in (X,Z,W)),
                      "K",digits(K),"degrees at X,Z",dwx,degree(Z,Ww),
                      "all eligible (left root,degree)",actual,flush=True)
                return
    print("seed variants: (r length,mode), survivor histogram, old-s1 losses")
    for k,v in sorted(stats.items()):
        print(k,dict(sorted(v.items())),oldlost[k])
    print("distinct transformed bases:",len(unique),
          "survivor histogram",dict(sorted(Counter(unique.values()).items())))
    print("tightest old-s1 loss (n,r,mode,h,K,[old root,new left root,degree]):",best)

run()
```
