```python
import itertools
from collections import Counter
import networkx as nx
import numpy as np

# Extract short, independently checkable packing certificates for the seven
# cores with live single masks. Ignore all P6 constraints on >=3 attachments:
# incompatibility even in this relaxation suffices.
codes = [
    r"MHS_YI\jDeX`sswg?", "MHCIIiRhTkXHuczG?", "MHCILUilehYgu_z??",
    "MHCILUjlehYgu_z??", "MHCILUjlehYhu_z??", "MHSIKukleOySt?xO?",
    "MHDISmfidWUosatC?"
]
h = 14
K = (1 << h) - 1
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
def append(A,m):
    return [a | ((m>>i & 1)<<len(A)) for i,a in enumerate(A)] + [m]
def p6(A):
    def extend(i,av,k):
        z = A[i]&av
        if k==5:
            return bool(z)
        na = av & ~A[i]
        return any(extend(j,na,k+1) for j in bits(z))
    return any(extend(i,((1<<len(A))-1)^(1<<i),1) for i in range(len(A)))

def run(code):
    G = nx.from_graph6_bytes(code.encode())
    A = [sum(1<<j for j in G[i]) for i in range(h)]
    cap = [10-a.bit_count() for a in A]
    base = append(A,0)
    L = np.zeros((2,256),dtype=np.uint32)
    for b in range(2):
        for s in range(1,256):
            i = 8*b+(s&-s).bit_length()-1
            L[b,s] = int(L[b,s&(s-1)]) | ((A[i]|1<<i) if i<h else 0)
    def single(m):
        B = append(base,m|1<<h)
        if p6(B):return 0
        N = np.array([a|1<<i for i,a in enumerate(B)], dtype=np.uint32)
        moves = [list(bits(int(a))) for a in N]
        W = K & ~(N[:,None] | N)
        while W[-1,-1]:
            P = L[0,W&255] | L[1,W>>8]
            Q = np.array([np.bitwise_and.reduce(P[d],axis=0) for d in moves])
            T = W & np.array([np.bitwise_and.reduce(Q[:,d],axis=1) for d in moves]).T
            if np.array_equal(T,W):break
            W = T
        w = int(W[-1,-1])
        return int(L[0,w&255]|L[1,w>>8])
    ms = np.array([m for m in range(1,K+1) if m.bit_count()<=9], dtype=np.uint32)
    for i,a in enumerate(A):
        for j in bits(a):
            for k in bits(A[j]&~(a|1<<i)):
                for l in bits(A[k]&~(a|A[j]|1<<j)):
                    p = (1<<i)|(1<<j)|(1<<k)|(1<<l)
                    ms = ms[(ms&p)!=(1<<i)]
    rows = [int(m) for m in ms if single(int(m))]
    R = len(rows)
    assert R
    def cut(t):
        k = min((m&t).bit_count() for m in rows)
        budget = sum(cap[i] for i in bits(t))
        return (budget//k,t.bit_count(),t,budget,k) if k else (100,0,0,0,0)
    bound,_,t,budget,k = min(map(cut,range(1,K+1)))
    print(code, "live rows",R,"cut vertices",tuple(bits(t)),"total capacity",budget,
          "minimum consumed per attachment",k,"bound",bound,flush=True)
    if bound<10:return
    # A nonedge incompatible with the induced-path test forces an edge
    # between every pair of copies of the corresponding types.
    forced = [[False]*R for _ in rows]
    for i,m in enumerate(rows):
        B = append(base,m|1<<h)
        for j,q in enumerate(rows):
            forced[i][j] = p6(append(B,q|1<<h))
    ub = [min(cap[b] for b in bits(m)) for m in rows]
    print("masks",rows,"sizes",list(map(int.bit_count,rows)),"multiplicity caps",ub,
          "forced-edge rows",["".join(str(int(x)) for x in line) for line in forced],flush=True)
    counts = Counter()
    z = [0]*R
    def check(i,left):
        if i<R:
            for a in range(min(left,ub[i])+1):
                z[i]=a
                check(i+1,left-a)
            return
        if left:return
        counts["ten within individual multiplicity caps"]+=1
        if any(sum(a for a,m in zip(z,rows) if m>>b&1)>cap[b] for b in range(h)):return
        counts["also within shared H capacities"]+=1
        for j,m in enumerate(rows):
            if z[j]:
                deg = 1+m.bit_count()+sum(a for a,f in zip(z,forced[j]) if f)-int(forced[j][j])
                if deg>10:return
        counts["also within forced attachment degrees"]+=1
    check(0,10)
    print("exact multiplicity counts",dict(counts),flush=True)

for code in codes:run(code)
```
