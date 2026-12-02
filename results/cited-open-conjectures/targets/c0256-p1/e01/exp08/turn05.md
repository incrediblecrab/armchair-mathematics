```python
from itertools import combinations_with_replacement
import numpy as np

def local_search(H):
    # For three generators in row r, absorb the low-address carries and
    # row shifts into independent rotations of rows 2r and 3r. A cutoff
    # selects a prefix of each row's list of accepted high coordinates.
    def row(d, w):
        return [(d+h) % H for h in range(H) if (h+w) % 3]

    profiles = [(d, w, row(d,w)) for d in range(H) for w in range(3)]
    cap = max(len(p) for _,_,p in profiles)
    order = np.full((len(profiles), cap+1), H, dtype=np.intp)
    csize = np.zeros_like(order, dtype=np.int16)
    for j, (_,_,p) in enumerate(profiles):
        order[j, 1:len(p)+1] = p
        csize[j] = np.minimum(np.arange(cap+1), len(p))

    best, cert = -1, None
    min_ordered = min_distinct = H**3
    for wa in range(3):
        A = np.array(row(0,wa))
        i,j,k = np.array(list(combinations_with_replacement(range(len(A)),3))).T
        x,y,z = A[i], A[j], A[k]
        pairs = ((x+y)%H, (x+z)%H, (y+z)%H)
        total = (x+y+z)%H
        need_a = k+1
        distinct = (i<j) & (j<k)
        multiplicity = np.where(distinct, 6, np.where(i==k, 1, 3))

        for db,wb,B in profiles:
            rank = np.full(H, len(B)+1, dtype=np.int16)
            rank[B] = np.arange(1,len(B)+1)
            need_b = np.maximum.reduce([rank[p] for p in pairs])

            # G[a,t] is the shortest B prefix producing a cube with
            # A prefix of length a and total t, or len(B)+1 if none.
            G = np.full((len(A)+1,H+1), len(B)+1, dtype=np.int16)
            np.minimum.at(G, (need_a,total), need_b)
            np.minimum.accumulate(G, axis=0, out=G)
            max_b = np.minimum.accumulate(G[:,order], axis=2)-1
            size = max_b + csize + np.arange(len(A)+1,dtype=np.int16)[:,None,None]
            value = int(size.max())
            if value > best:
                a,u,c = np.unravel_index(size.argmax(),size.shape)
                dc,wc,_ = profiles[u]
                best = value
                cert = (wa,int(a),db,wb,int(max_b[a,u,c]),dc,wc,int(csize[u,c]))

            if H == 64:
                # For L=63 all rows have exactly 42 accepted points.
                hit = (need_a <= 42) & (need_b <= 42)
                for strict in (False,True):
                    use = hit & distinct if strict else hit
                    by_total = np.zeros(H+1,dtype=np.int64)
                    np.add.at(by_total,total[use],multiplicity[use])
                    val = int(by_total[order[:,1:43]].sum(axis=1).min())
                    if strict:
                        min_distinct = min(min_distinct,val)
                    else:
                        min_ordered = min(min_ordered,val)

    wa,a,db,wb,b,dc,wc,c = cert
    A,B,C = row(0,wa)[:a],set(row(db,wb)[:b]),set(row(dc,wc)[:c])
    assert len(A)+len(B)+len(C) == best
    assert not any((x+y)%H in B and (x+z)%H in B and (y+z)%H in B
                   and (x+y+z)%H in C for x,y,z in combinations_with_replacement(A,3))
    print("H, exact local maximum, attaining (wa,a,db,wb,b,dc,wc,c):",
          H,best,cert)
    print("global upper bounds, empty/allowed row 0, versus target:",
          10*best+cap,10*best+2*cap,20*H)
    if H == 64:
        print("cutoff 63: exact local minimum ordered triples, all / distinct:",
              min_ordered,min_distinct)
        print("30 distinct source rows: universal lower bound on ordered triples",
              "with seven distinct sums:",30*min_distinct)

for height in (8,16,32,64):
    local_search(height)
```
