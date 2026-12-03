```python
from collections import Counter
import itertools, time
import numpy as np
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def append(A, m):
    return [a | ((m >> i & 1) << len(A)) for i,a in enumerate(A)] + [m]

def path6(A):
    def dfs(i, avail, k):
        a = A[i] & avail
        if k == 5:
            return bool(a)
        return any(dfs(j, avail & ~A[i], k+1) for j in bits(a))
    return any(dfs(i, ((1 << len(A))-1) ^ (1 << i), 1) for i in range(len(A)))

def game(A, h, x, y):
    n = len(A)
    K = (1 << h)-1
    N = [a | (1 << i) for i,a in enumerate(A)]
    moves = [list(bits(a)) for a in N]
    L = np.zeros((2,256), dtype=np.uint32)
    for b in range(2):
        for s in range(1,256):
            i = 8*b+(s & -s).bit_length()-1
            L[b,s] = int(L[b,s & (s-1)]) | (N[i] & K if i<h else 0)
    z = np.array(N,dtype=np.uint32)
    W = K & ~(z[:,None] | z)
    while W[x,y]:
        P = L[0,W & 255] | L[1,W >> 8]
        Q = np.array([np.bitwise_and.reduce(P[d],axis=0) for d in moves])
        T = W & np.array([np.bitwise_and.reduce(Q[:,d],axis=1) for d in moves]).T
        if np.array_equal(W,T):
            break
        W = T
    w = int(W[x,y])
    return w, int(L[0,w & 255] | L[1,w >> 8])

def masks(A):
    h = len(A)
    ms = np.arange(1,1<<h, dtype=np.int32)
    deg = [a.bit_count() for a in A]
    ms = ms[np.array([int(m).bit_count()<=9 for m in ms])]
    for i,d in enumerate(deg):
        if d==10:
            ms = ms[ms & (1<<i)==0]
    # Reject an endpoint-only hit on an oriented induced P4 of H.
    for i,a in enumerate(A):
        for j in bits(a):
            for k in bits(A[j] & ~a & ~(1<<i)):
                for l in bits(A[k] & ~(a|A[j]|1<<j)):
                    p = (1<<i)|(1<<j)|(1<<k)|(1<<l)
                    ms = ms[(ms & p)!=(1<<i)]
    return [int(m) for m in ms if not path6(append(append(A,int(m)),1<<h))]

def test(code):
    G = nx.from_graph6_bytes(code.encode())
    h = len(G)
    A = [sum(1<<j for j in G[i]) for i in range(h)]
    assert not path6(A) and game(A,h,0,0)[0]
    ms = masks(A)
    selfstart = {}
    for m in ms:
        B = append(append(A,m),1<<h)
        w,r = game(B,h,h,h)
        if r:
            selfstart[m] = r
    rows = sorted(selfstart)
    pair = {}
    tally = Counter()
    for i,m in enumerate(rows):
        for j in range(i,len(rows)):
            q = rows[j]
            if any(a.bit_count()+((m>>b)&1)+((q>>b)&1)>10 for b,a in enumerate(A)):
                continue
            for edge in (0,1):
                if max(m.bit_count(),q.bit_count())+1+edge>10:
                    continue
                B = append(append(append(A,m),q | (edge<<h)),3<<h)
                if path6(B):
                    continue
                tally["feasible",edge,m==q] += 1
                w,r = game(B,h,h,h+1)
                if r:
                    tally["surviving",edge,m==q] += 1
                    pair[i,j,edge] = r
    # First search a relaxation: require the degrees in H, and a
    # locally feasible edge status per pair, but not consistency of
    # degrees or induced paths involving three or more attachments.
    levels = Counter()
    hits = []
    def visit(ids,starts,caps,lo):
        levels[len(ids)] += 1
        if len(ids)==10:
            hits.append((ids,starts))
            return True
        for j in range(lo,len(rows)):
            m = rows[j]
            if any(caps[b]==0 for b in bits(m)):
                continue
            s = starts & selfstart[m]
            for i in ids:
                s &= pair.get((i,j,0),0) | pair.get((i,j,1),0)
            if s:
                cc = caps.copy()
                for b in bits(m):
                    cc[b]-=1
                if visit(ids+(j,),s,cc,j):
                    return True
        return False
    visit((),(1<<h)-1,[10-a.bit_count() for a in A],0)
    print("core",code,"internal degrees",sorted(map(int.bit_count,A)))
    print("P6-free single masks",len(ms),"surviving same-vertex openings",len(rows),
          "distinct-vertex pair counts (stage,edge,equal masks)",dict(tally))
    print("assembly nodes by depth",dict(sorted(levels.items())),
          "first relaxed survivor",[(tuple(rows[i] for i in ids),s) for ids,s in hits])
    print("surviving single masks and start sets",selfstart,flush=True)

test("MheA@GUAqDgFOLOk_")
```
