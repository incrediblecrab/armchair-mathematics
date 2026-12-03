```python
from itertools import product
from collections import Counter, deque
import numpy as np

I, C = range(5), range(4)
def shift(w,t):
    return w[t:]+w[:t]
def canon(w):
    d = {c:j for j,c in enumerate(dict.fromkeys(w))}
    return tuple(d[c] for c in w)
def proper(w):
    return all(w[i]!=w[i-1] for i in I)
Q = [q for q in product(C,repeat=5) if proper(q)]
P = sorted({canon(q) for q in Q})
K = [k for k in product(range(5),repeat=5)
     if sum(k)==5 and k==min(shift(k,t) for t in I)]
A = np.arange(1024,dtype=np.uint16)[:,None]
def bits(colors):
    return sum(1<<c for c in set(colors))
def terminal(p):
    x = set(C)-{p[i] for i in (0,2,3,4)}
    y = set(C)-{p[i] for i in (0,1,2)}
    return any(a!=b for a in x for b in y)
def wordbit(w):
    return 1<<P.index(canon(w))
qb = np.array([wordbit(q) for q in Q],dtype=np.uint16)
rot = [[sum(wordbit(shift(p,t)) for i,p in enumerate(P) if s>>i&1)
        for t in I] for s in range(1<<len(P))]
T = sum(wordbit(p) for p in P if terminal(p))
cap = sum(wordbit(p) for p in P if len(set(p))==3)

# Deliberately retain only boundaries ALREADY seeing three colors at
# every vertex. Unlike the preceding strong search, allow equal skeleton
# colors on edges not constrained by a marked face.
def tables(k):
    J, faces, a = [], [], 0
    for j,n in enumerate(k):
        J.append(tuple((a+t)%5 for t in range(n+1)))
        for t in range(n):
            faces.append((a,(a+1)%5,5+j))
            a=(a+1)%5
        faces.append((a,5+j,5+(j+1)%5))
    inc = [sum(1<<f for f,tri in enumerate(faces) if v in tri) for v in range(10)]
    inv = [[j for j in I if i in J[j]] for i in I]
    touch = [(A&b)!=0 for b in inc]
    tab = np.zeros((1024,len(P)),np.uint16)
    root = np.zeros((2,1024),np.uint16)  # 0: any cap mask; 1: plain cap exactly
    for z,p in enumerate(P):
        badfaces, qbad, add = [], [], []
        for q in Q:
            w = p+q
            badfaces.append(sum(1<<f for f,(a,b,c) in enumerate(faces)
                                if len({w[a],w[b],w[c]})<3))
            qbad.append([len({q[j-1],q[(j+1)%5],*(p[i] for i in J[j])})<3 for j in I])
            add.append([bits(q[j] for j in inv[i]) for i in I])
        ok = (A&np.array(badfaces,np.uint16))==0
        for j,b in enumerate(np.array(qbad).T):
            ok &= (~b)|touch[j+5]
        tab[:,z] = np.bitwise_or.reduce(ok*qb,axis=1)
        add = np.array(add,np.uint8)
        for h in C:
            okh = ok.copy()
            for i in I:
                seen = bits((h,p[i-1],p[(i+1)%5]))
                need = np.array([(seen|int(b)).bit_count()<3 for b in add[:,i]])
                okh &= (~need)|touch[i]
            im = np.bitwise_or.reduce(okh*qb,axis=1)
            root[1] |= im
            if h not in p:
                root[0] |= im
    return tab,root

tabs, roots = zip(*(tables(k) for k in K))
tables_all = np.concatenate(tabs)
roots_all = np.concatenate(roots,axis=1)
print("Proper-rim orbits",len(P),"collar geometries modulo rotations",len(K),
      "geometry/mask pairs",len(tables_all),flush=True)

def minimal(values):
    out=[]
    for s in sorted({min(rot[int(s)]) for s in values},key=int.bit_count):
        if not any((s&r)==r for b in out for r in rot[b]):
            out.append(s)
    return out

def stats(name,first):
    ss = minimal(first)
    print(name,"first-layer min orbit counts",Counter(int(x).bit_count() for x in first).most_common(),
          "minimal supports",ss,flush=True)
    basis=set(ss)
    todo=deque((s,1) for s in ss)
    checked=0
    while todo:
        s,d=todo.popleft()
        if s not in basis:
            continue
        checked+=1
        if any((u&T)==0 for u in rot[s]):
            print(name,"restricted witness misses terminal, depth",d,
                  "support",[P[i] for i in range(len(P)) if s>>i&1],flush=True)
            return
        vals=[]
        for u in set(rot[s]):
            idx=[i for i in range(len(P)) if u>>i&1]
            v=np.bitwise_or.reduce(tables_all[:,idx],axis=1)
            if np.any(v==0):
                a=int(np.flatnonzero(v==0)[0])
                print(name,"empty all-saturated successor at depth",d+1,
                      "prior support",[P[i] for i in idx],"k",K[a//1024],
                      "mask",a%1024,flush=True)
                return
            vals.extend(np.unique(v))
        for v in minimal(vals):
            if any((v&r)==r for b in basis for r in rot[b]):
                continue
            basis={b for b in basis if not any((b&r)==r for r in rot[v])}
            basis.add(v)
            todo.append((v,d+1))
    print(name,"CLOSED",checked,"minimal supports",
          [[P[i] for i in range(len(P)) if b>>i&1] for b in sorted(basis)],
          "worst terminal hits",min((u&T).bit_count() for b in basis for u in rot[b]),flush=True)

print("zero layers, fully marked:",24*cap.bit_count(),24*(cap&T).bit_count())
stats("fully marked cap",np.bitwise_or.reduce(tables_all[:,[i for i in range(len(P)) if cap>>i&1]],axis=1))
stats("plain cap",roots_all[1])
stats("any cap mark mask, proper wheel seed",roots_all[0])
```
