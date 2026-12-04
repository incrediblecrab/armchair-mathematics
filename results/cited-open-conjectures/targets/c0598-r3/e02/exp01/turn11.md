```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def bm(I):
    return sum(1 << i for i in I)

def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def embedding(h, clone):
    rows = [(i,(i+2)%5) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    A = [bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    d = len(rows)
    V = [bm(z) for k in (3,2) for z in combinations(range(d),k)]
    for special in (range(5) if clone else [-1]):
        opts = [[x for x in V if x.bit_count()==3-(i==special) and
                 all((not x&a)==(i==j) for j,a in enumerate(A))] for i in range(5)]
        def extend(P):
            i = len(P)
            if i==5: return P
            for x in opts[i]:
                if all((not x&y)==((i-j)%5 in (2,3)) for j,y in enumerate(P)):
                    Z = extend(P+[x])
                    if Z is not None: return Z
        W = extend([])
        if W is not None: return A,W,d,special

def graph(emb,p):
    A,W,d,j = emb
    if j<0: return A+W,10
    return A+[w for i,w in enumerate(W) if i!=j]+[W[j]|(1<<(d+l)) for l in range(p)],9

def adj(V):
    return [bm(j for j,y in enumerate(V) if not x&y) for x in V]

def pathcounts(N):
    counts = [0]*7
    def rec(v,F,k):
        counts[k] += 1
        if k<6:
            for w in ids(F&N[v]):
                rec(w,F&~N[v],k+1)
    for v in range(len(N)):
        rec(v,((1<<len(N))-1)^(1<<v),1)
    assert all(c%2==0 for c in counts[2:])
    return [counts[1]]+[c//2 for c in counts[2:]]

def exact(N,t,k):
    n=len(N)
    M=[list(ids(a|(1<<i))) for i,a in enumerate(N)]
    def canon(C,r):
        mult=Counter(c for c in C if c>=t)
        cops=[c for c in C if c<t]
        a=t
        if r>=t:
            cops.extend([t]*mult.pop(r,0))
            r=t
            a+=1
        for size in sorted(mult.values(),reverse=True):
            cops.extend([a]*size)
            a+=1
        return tuple(sorted(cops)),r
    small=min(n,t+k+1)
    states=sorted({canon(c,r) for c in combinations_with_replacement(range(small),k)
                   for r in range(small)})
    idx={s:i for i,s in enumerate(states)}
    E=[]; F=[]; captured=[]
    @lru_cache(maxsize=300000)
    def target(c,r):
        return idx[canon(c,r)]
    for c,r in states:
        old=max((z+1 for z in (*c,r) if z>=t),default=t)
        cap=old+k
        E.append({target(tuple(sorted(z)),r) for z in
                  product(*([u for u in M[v] if u<cap] for v in c))})
        F.append({target(c,u) for u in M[r] if u<old+1})
        captured.append(r in c)
    W=captured[:]
    rank=[0 if v else None for v in W]
    j=0
    while True:
        # F contains the robber pass; E contains all joint moves including
        # individual passes and repeated destinations. Terminal states do
        # not give the robber an opportunity to escape a capture.
        R=[cap or all(W[z] for z in f) for cap,f in zip(captured,F)]
        W2=[cap or any(R[z] for z in e) for cap,e in zip(captured,E)]
        if W2==W: break
        j+=1
        for i in range(len(W)):
            if W2[i] and not W[i]: rank[i]=j
        W=W2
    starts={}
    for i,(c,r) in enumerate(states):
        c0=canon(c,-1)[0]
        starts.setdefault(c0,[]).append(i)
    good=[max(rank[i] for i in L) for L in starts.values() if all(W[i] for i in L)]
    trap={i for i in range(len(W)) if not W[i]}
    if trap:
        assert all(not captured[i] and all(not captured[z] and F[z]&trap for z in E[i])
                   for i in trap)
    return (len(states),len(trap),len(starts),len(good),min(good,default=None))

base=None
for h in (0,1,2):
    for cl in (False,True):
        emb=embedding(h,cl)
        print('Petersen embedding',h,'cloned' if cl else 'ground',emb,flush=True)
        if emb and cl and base is None: base=emb
assert base is not None
print('columns: p, induced P1..P6 counts by vertex set, then for 2 and 3 cops:',
      '(cop-turn orbits, evading orbits, initial placement orbits, winning initial orbits, optimal worst cop turns)')
cache={}
for p in range(1,15):
    V,t=graph(base,p)
    N=adj(V)
    # Once p>=2k+1 every simultaneous cop transition has enough fresh
    # clone labels; a robber transition uses at most k+2 labels.
    res=[]
    for k in (2,3):
        q=min(p,2*k+1)
        if (q,k) not in cache:
            U,s=graph(base,q)
            cache[q,k]=exact(adj(U),s,k)
        res.append(cache[q,k])
    print(p,pathcounts(N),*res,flush=True)
```
