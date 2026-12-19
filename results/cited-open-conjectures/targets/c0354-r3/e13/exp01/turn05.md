```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()
H = 13
ab = [(a,d-a) for d in range(6) for a in range(d+1)]

def S(t,k):
    return sum(comb(t,j) for j in range(k+1))

def splits(p,q):
    return [2*S(p+2*i,i)*S(q+12-2*i,6-i) for i in range(7)]

def graph():
    words = np.arange(8192,dtype=np.int16)
    pre = np.zeros((14,8192),dtype=np.int8)
    for h in range(1,14):
        pre[h] = pre[h-1]+((words>>(h-1))&1)
    peak = np.maximum.reduce([2*pre[h]-h for h in range(14)])
    ul,gl = [],[]
    for g,(a,b) in enumerate(ab):
        u = words[peak >= np.maximum(2*a,2*pre[-1]+2*b-13)]
        ul.extend(u)
        gl.extend([g]*len(u))
    u,g = np.array(ul,dtype=np.int16),np.array(gl)
    a,b = np.array(ab,dtype=np.int8)[g].T
    k = pre[-1,u]
    D = np.zeros((8192,8192),dtype=np.int8)
    for h in range(1,14):
        for i in range(0,8192,128):
            sl = slice(i,i+128)
            np.maximum(D[sl],pre[h,sl,None]+pre[h,None,:]-h,out=D[sl])
    seen,rep,ids = {},[],[]
    for i,ui in enumerate(u):
        conf = D[ui,u] < np.maximum(a[i]+a,k[i]+k+b[i]+b-13)
        assert not conf[i]
        key = np.packbits(conf,bitorder="little").tobytes()
        cl = seen.get(key)
        if cl is None:
            cl = len(rep)
            rep.append(i)
            seen[key] = cl
        ids.append(cl)
    del D
    ids,rep = np.array(ids),np.array(rep)
    n = len(rep)
    arr = np.empty((n,(n+7)//8),dtype=np.uint8)
    for key,cl in seen.items():
        arr[cl] = np.packbits(np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                              bitorder="little")[rep],bitorder="little")
    assert len(u)==28382 and n==19041
    return a,u,b,k,g,ids,arr,pre

a,u,b,k,g,ids,arr,pre = graph()
n = len(arr)
pc = np.array([j.bit_count() for j in range(256)],dtype=np.uint8)
deg = pc[arr].sum(axis=1)
assert int(deg.sum())==63531860
profindex = {(int(A),int(U),int(B)):j for j,(A,U,B) in enumerate(zip(a,u,b))}

def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")

def weights(p,q):
    z = np.array([comb(p,A)*comb(q,B) for A,B in ab],dtype=np.int64)
    return z[g]

def summed(w,idx):
    out = np.zeros(n,dtype=np.int64)
    np.add.at(out,idx,w)
    return out

def order(p,q,alpha=.5,seed=0):
    w = summed(weights(p,q),ids)
    perm = np.lexsort((np.random.default_rng(seed).random(n),
                       deg/np.maximum(w,1)**alpha))
    inv = np.empty_like(perm)
    inv[perm] = np.arange(n)
    rows = [bits(np.unpackbits(arr[t],bitorder="little")[perm]) for t in perm]
    return rows, inv[ids]

def cover(rows,weights,allowed=None):
    active = bits(weights>0)
    if allowed is not None:
        active &= allowed
    rem = weights.tolist()
    cost = 0
    while active:
        candidates = active
        clique = []
        while candidates:
            j = (candidates & -candidates).bit_length()-1
            clique.append(j)
            candidates &= rows[j]
        charge = min(rem[j] for j in clique)
        cost += charge
        for j in clique:
            rem[j] -= charge
            if rem[j]==0:
                active ^= 1<<j
    return cost

# Turn 4 proved every still-open pair lies in this box. Recheck the
# whole box so that no persistent file or unprinted case list is needed.
todo = {(p,q): max(splits(p,q)) for p in range(2,14) for q in range(p,42)}
best = {t:10**22 for t in todo}
for x,y,alpha,seed in [(3,6,.5,0),(2,3,.35,1),(4,6,.7,1),(3,3,.5,2),
                       (2,4,.85,0)]:
    rows,idx = order(x,y,alpha,seed)
    for p,q in todo:
        best[p,q] = min(best[p,q], cover(rows,summed(weights(p,q),idx)))
    todo = {t:P for t,P in todo.items() if best[t]>P}
    print("Fixed order",(x,y,alpha,seed),"still open",len(todo),
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>110:
        break
print("Direct survivors (p,q,upper minus product):",
      [(p,q,best[p,q]-P) for (p,q),P in sorted(todo.items())],flush=True)

def markers(p,q,i,rw):
    # For each rank and each threshold violation use its leftmost
    # violating set. Any shifted family having this violation contains it.
    X,Y = p+2*i,q+12-2*i
    n0 = p+q+13
    rank = p-a+k+b
    badleft = p-a+pre[2*i,u] < p+i
    badright = k-pre[2*i+1,u]+b > 6-i
    events = []
    for side,bad in [('L',badleft),('R',badright)]:
        for t in sorted(set(map(int,rank[bad & (rw>0)]))):
            if side=='L':
                l = min(t,p+i-1)
                m = (1<<l)-1 | (((1<<(t-l))-1)<<X)
            else:
                r = max(7-i,t-(n0-Y))
                m = (1<<(t-r))-1 | (((1<<r)-1)<<(n0-Y))
            key = (p-(m&((1<<p)-1)).bit_count(),(m>>p)&8191,(m>>(p+13)).bit_count())
            j = profindex[key]
            group = np.flatnonzero(bad & (rank==t) & (rw>0))
            assert j in group
            events.append((side,t,j,group))
    return events

def branch_split(p,q):
    P = max(splits(p,q))
    i = splits(p,q).index(P)
    rows,idx = order(p,q)
    rw = weights(p,q)
    ev = markers(p,q,i,rw)
    # First test the weakest restrictions, so later branches can exclude
    # all profiles from their already-tested rank/threshold events.
    ev.sort(key=lambda e:rows[idx[e[2]]].bit_count())
    available = rw.copy()
    w = summed(available,idx)
    excess = []
    upper = 0
    for side,t,j,group in ev:
        if available[j]:
            B = cover(rows,w,~rows[idx[j]])
            upper = max(upper,B)
            if B>P:
                excess.append((side,t,B-P))
        np.subtract.at(w,idx[group],available[group])
        available[group] = 0
    assert int(w.sum()) <= P
    upper = max(upper,int(w.sum()))
    return i,len(ev),upper,excess,int(w.sum())

priority = [(2,2),(2,3),(2,4),(3,3)]
for p,q in priority + sorted(set(todo)-set(priority)):
    if monotonic()-start>250:
        break
    if (p,q) not in todo:
        continue
    i,ne,ub,exc,inside = branch_split(p,q)
    print("Split branches",(p,q),"i",i,"events",ne,"product",todo[p,q],
          "max upper",ub,"inside",inside,"unclosed events (side,rank,gap)",exc,
          "seconds",round(monotonic()-start,1),flush=True)
```
