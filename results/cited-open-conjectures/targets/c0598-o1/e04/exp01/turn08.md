```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(items):
    return sum(1 << v for v in set(items))

def rot(t,s):
    return ((t << s) | (t >> (6-s))) & 63

def build(T, missing):
    n = 6+len(T)
    A = [0]*n
    for a,b in combinations(range(n),2):
        if b<6:
            e = (a-b)%6 in (1,5)
        elif a<6:
            e = T[b-6] & (1<<a)
        else:
            e = (T[a-6],T[b-6]) not in missing
        if e:
            A[a] |= 1<<b
            A[b] |= 1<<a
    return A

def path_cert(A):
    full = (1<<len(A))-1
    counts = [0]*7
    cyc = Counter()
    def extend(p, free):
        h = len(p)
        counts[h] += 1
        if h==6:
            return
        if h==5:
            closing = A[p[0]] & A[p[-1]] & ~bm(p)
            for u in p[1:-1]:
                closing &= ~A[u]
            for w in bits(closing):
                cyc[bm((*p,w))] += 1
        for w in bits(A[p[-1]] & free):
            extend((*p,w),free & ~A[p[-1]])
    for v in range(len(A)):
        extend((v,),full ^ (1<<v))
    assert all(c==12 for c in cyc.values())
    return counts[1:],len(cyc)

def game(A,allowed,k):
    n = len(A)
    full = (1<<n)-1
    N = [a | 1<<v for v,a in enumerate(A)]
    m = len(allowed)
    # One uint64 stores all safe robber choices. Ordered cops let the
    # universal quantifier over simultaneous moves factor along the k axes.
    moves = [[j for j,w in enumerate(allowed) if N[v] & (1<<w)] for v in allowed]
    safe = np.full((m,)*k,full,dtype=np.uint64)
    for axis in range(k):
        dims = [1]*k
        dims[axis] = m
        safe &= np.array([full ^ N[v] for v in allowed],dtype=np.uint64).reshape(dims)
    tab = np.zeros(((n+7)//8,256),dtype=np.uint64)
    for j in range(len(tab)):
        for y in range(1,256):
            b = y & -y
            v = 8*j+b.bit_length()-1
            tab[j,y] = int(tab[j,y^b]) | (N[v] if v<n else 0)
    multisets = list(combinations_with_replacement(range(m),k))
    select = tuple(np.array(idx) for idx in zip(*multisets))
    def near(S):
        R = np.zeros_like(S)
        for j,t in enumerate(tab):
            R |= t[((S >> (8*j)) & 255).astype(np.intp)]
        return R
    layers = []
    first = None
    while True:
        sizes = [int(x).bit_count() for x in safe[select]]
        layers.append(sum(sizes))
        if first is None and 0 in sizes:
            first = (len(layers),tuple(allowed[v] for v in multisets[sizes.index(0)]))
        R = near(safe)
        for axis in range(k):
            view = np.moveaxis(R,axis,0)
            z = np.stack([np.bitwise_and.reduce(view[js],axis=0) for js in moves])
            R = np.moveaxis(z,0,axis)
        nxt = safe & R
        if np.array_equal(nxt,safe):
            return layers,sorted(Counter(sizes).items()),first,safe
        safe = nxt

def verify(T,missing,name,detail):
    A = build(T,missing)
    n = len(A)
    def label(v):
        return f"r{v}" if v<6 else f"x{T[v-6]:02x}"
    paths,holes = path_cert(A)
    assert paths[-1]==0
    print(name,"order",n,"edges",paths[1]//2,"exterior nonedges",len(missing),
          "oriented induced paths 1..6",paths,"induced C6s",holes,flush=True)
    for allowed,k in [(list(range(6)),3)]+[(list(range(n)),s) for s in (1,2,3)]:
        layers,hist,win,S = game(A,allowed,k)
        print(" ",("rim" if len(allowed)==6 else "unrestricted"),k,
              "multiset layers",layers,"winning start",
              (win[0],tuple(map(label,win[1]))) if win else None,flush=True)
        if len(allowed)==6:
            print("  rim fixed-point multiplicities:",hist)
            if detail:
                for c in ((0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,4)):
                    print("  ",c,tuple(map(label,bits(int(S[c])))))
        if k==1 and detail:
            print("  one-cop fixed-point multiplicities:",hist)
    return A

# The compact witness: include each nonconsecutive three-set. Delete an
# exterior edge precisely when the two triples contain the same diameter
# and their third elements lie on opposite open arcs between its endpoints.
consecutive = {rot(7,s) for s in range(6)}
T = [t for t in range(1,64) if t.bit_count()==3 and t not in consecutive]
missing = set()
for i in range(3):
    D = bm((i,i+3))
    for j in (1,2):
        for h in (4,5):
            missing.add(tuple(sorted((D | 1<<((i+j)%6),D | 1<<((i+h)%6)))))
A = verify(T,missing,"diameter/arc construction",True)
u,v = (6+T.index(t) for t in (0x15,0x2a))
assert (A[u]|A[v]|1<<u|1<<v)==(1<<20)-1
print("complementary alternating exterior triples dominate")

# Independently verify the two larger SAT realizations. Rotation symmetry
# reconstructs every nonedge from rows with orbit-minimal first endpoint.
T = [t for t in range(1,64) if t.bit_count() in (2,3)
     and t not in {rot(3,s) for s in range(6)}]
rows1 = """
05:09,0d,11,14,15,19,1c,24,25,28,29,2c,31,34,38
07:09,0d,11,14,15,19,1c,24,25,28,29,2c,31,34,38
09:0a,0b,0d,0e,11,19,28,29,31,38
0b:0e,11,19,28,29,31,38
0d:11,19,28,29,31,38
15:1c,31
"""
rows2 = """
05:07,09,0d,11,14,15,19,1c,25,28,29,2c,31,34,38
07:09,0d,11,14,15,19,1c,24,25,28,29,2c,31,34,38
09:0a,0b,0d,0e,31,38
0a:0e,11,13,19,1a,22,23,28,29,2a,31,32,38
0b:0e,11,19,28,29,31,38
0d:11,19,28,29,31,38
0e:11,12,13,19,1a,22,23,28,29,2a,31,32,38
15:1c,31
16:1c,22,23,31,32
1a:22,23,31,32
2a:38
"""
for step,rows in ((1,rows1),(2,rows2)):
    missing = set()
    for row in rows.split():
        a,bs = row.split(":")
        for b in bs.split(","):
            for s in range(0,6,step):
                missing.add(tuple(sorted((rot(int(a,16),s),rot(int(b,16),s)))))
    verify(T,missing,f"35-vertex rotation step {step}",False)
```
