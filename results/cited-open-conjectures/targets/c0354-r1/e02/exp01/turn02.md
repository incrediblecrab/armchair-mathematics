```python
from math import comb
from time import monotonic
import numpy as np

def K(m,t):
    e = (m-t) % 2
    r = m-e
    return (1 << e)*sum(comb(r,j) for j in range((r-t)//2+1))

def bitset(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

def members(b):
    while b:
        x = b & -b
        yield x.bit_length()-1
        b ^= x

def run(s,points,seconds):
    # A word consists of p initial bits with u zeros, s middle bits z,
    # and q final bits with v ones. Before cut p the excess is <= i < p;
    # after cut p+s the suffix has length < q, so no such cut can witness both.
    Z = 1 << s
    T = np.zeros((Z,s+1),np.int16)
    for j in range(s):
        T[:,j+1] = T[:,j]+((np.arange(Z)>>j)&1)
    H = np.zeros((Z,Z),np.int16)
    for j in range(1,s+1):
        col = T[:,j]
        np.maximum(H,col[:,None]+col[None,:]-j,out=H)
    L = H+s-T[:,-1,None]-T[None,:,-1]
    types = [(z,u,v) for z in range(Z)
             for u in range(int(H[z,z])//2+1)
             for v in range(int(L[z,z])//2+1)]
    zs,us,vs = np.array(types,dtype=np.int16).T
    groups = {}
    for i,(z,u,v) in enumerate(types):
        row = bitset((H[z,zs]>=u+us)&(L[z,zs]>=v+vs))
        assert (row>>i)&1
        groups.setdefault(row,[]).append(i)
    del H,L
    rows = list(groups)
    N,C = len(types),len(rows)
    reps = np.array([groups[row][0] for row in rows])
    adj = [bitset(np.unpackbits(np.frombuffer(row.to_bytes((N+7)//8,"little"),np.uint8),
                                bitorder="little")[reps]) for row in rows]
    full = (1<<C)-1
    bad = [full^a for a in adj]
    drop = [sum(1<<j for j in members(a) if (adj[j]&~a)==0) for a in adj]

    powers = sorted(set((u,v) for z,u,v in types))
    cols = {k:i for i,k in enumerate(powers)}
    coeff = np.zeros((C,len(cols)),dtype=np.int64)
    for i,row in enumerate(rows):
        for j in groups[row]:
            _,u,v = types[j]
            coeff[i,cols[u,v]] += 1
    evals = np.array([[comb(p,u)*comb(q,v) for u,v in powers] for p,q in points],
                     dtype=np.int64)
    P = np.array([max(K(p+j,p)*K(q+s-j,q) for j in range(s+1)) for p,q in points],
                 dtype=np.int64)
    total = np.array([sum(comb(p+q+s,min(j,s-j)) for j in range(s+1)) for p,q in points],
                     dtype=np.int64)
    assert np.array_equal(evals@coeff.sum(axis=0),total)
    bufsize = (C+7)//8
    deadline = monotonic()+seconds
    stack = [(full,np.arange(len(points)))]
    nodes = leaves = 0
    while stack and monotonic()<deadline:
        S,ids = stack.pop()
        nodes += 1
        inS = np.unpackbits(np.frombuffer(S.to_bytes(bufsize,"little"),dtype=np.uint8),
                            bitorder="little",count=C).view(np.bool_)
        poly = coeff[inS].sum(axis=0)
        ids = ids[(evals[ids]@poly)>P[ids]]
        if not len(ids):
            leaves += 1
            continue
        best = (-1,-1)
        branch = None
        for i in members(S):
            incompatible = S&bad[i]
            if incompatible:
                omitted = S&drop[i]
                a,b = incompatible.bit_count(),omitted.bit_count()
                score = min(a,b),max(a,b)
                if score>best:
                    best,branch = score,(incompatible,omitted)
        if branch is None:
            ind = int(ids[0])
            p,q = points[ind]
            used = [types[j] for i in members(S) for j in groups[rows[i]]
                    if types[j][1]<=p and types[j][2]<=q]
            print("CANDIDATE for independent expansion/check:",(p+q+s,p,q),
                  "size",int(evals[ind]@poly),"benchmark",int(P[ind]),
                  "types (z low bit first,u initial zeros,v final ones)",used,flush=True)
            return True
        stack.extend((S^part,ids) for part in branch)
    unknown = {int(i) for _,ids in stack for i in ids}
    print("slack",s,"profiles/classes",N,C,"nodes/pruned",nodes,leaves,
          "completed exclusions",len(points)-len(unknown),"of",len(points),
          "unknown",([points[i] for i in sorted(unknown)] if len(unknown)<=16 else len(unknown)),
          "P for (2,2),(2,3),(5,9),(24,24),(100,100)",
          [(int(P[points.index(k)]),points.index(k) not in unknown)
           for k in [(2,2),(2,3),(5,9),(24,24),(100,100)]],flush=True)
    return False

points = [(p,q) for q in range(2,25) for p in range(2,q+1)]
points += [(2,100),(5,100),(15,50),(50,100),(100,100)]
for s in range(4,11):
    if run(s,points,22):
        break
```
