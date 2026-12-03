```python
from itertools import product
from collections import Counter, defaultdict
from pysat.solvers import Solver

def mul(a,b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length()-1)
        b ^= j
    return v

def rev(a,d):
    return int(f"{a:0{d+1}b}"[::-1],2)

# Complete normalized reciprocal-factor census at k=1, including
# noncoprime factorizations; deduplicate by the actual outer pair.
def outers():
    n = 3
    pairs = set()
    for r in (0,1):
        for d in range(n//2+1):
            for U in product(range(1,2<<d),repeat=r+1):
                if not any(j&1 for j in U) or max(U).bit_length()!=d+1:
                    continue
                V = tuple(rev(j,d) for j in U[::-1])
                for T in product(range(1,2<<(n-2*d)),repeat=4-2*r):
                    def cols(U):
                        h = [0]*4
                        for i,j in enumerate(U):
                            for l,t in enumerate(T):
                                h[2*i+l] ^= mul(mul(j,j),t)
                        return tuple(h)
                    A,B = cols(U),cols(V)
                    if A==B or not all(A) or not all(B):
                        continue
                    if all(h[0]|h[1]|h[2]|h[3]==15 for h in (A,B)):
                        pairs.add((A,B))
    return pairs

def points(cols):
    return {(-5+3*i,-5+3*j) for i,col in enumerate(cols)
            for j in range(4) if col>>j&1}

def trial(cols1,cols2):
    A,B = points(cols1),points(cols2)
    mid = [(x,z) for x in range(-11,12,2) if x!=1
                 for z in range(-11,12,2) if z!=1]
    idx = {p:i for i,p in enumerate(mid)}
    H = defaultdict(int)
    for i,(x,z) in enumerate(mid):
        for v,h in A:
            H[v+x,h+z] ^= 1<<i
        for v,h in B:
            H[v-x,h-z] ^= 1<<i
    def apex(s,w):
        t = idx.get((-1-2*s,-1-2*w))
        return 0 if t is None else 1<<t
    piv = {}
    def reduce_row(v):
        while v and (p:=v.bit_length()-1) in piv:
            v ^= piv[p]
        return v
    def add(v):
        v = reduce_row(v)
        if v:
            piv[v.bit_length()-1] = v
    for (s,w),v in H.items():
        if s < -6 or s > 5:
            add(v)
    for s in (-6,5,-3,2):
        for w in range(-25,26):
            add(H[s,w]^apex(s,w))
    if any(not any(reduce_row(1<<i) for i,(x,z) in enumerate(mid) if x==v)
           for v in (-11,11)):
        return "extremes impossible",None
    L = {-h for v,h in A if v==1}
    W = range(-25,26)
    for w in W:
        lm = sum(1<<i for i,(x,z) in enumerate(mid) if x==-1 and z-w in L)
        assert not reduce_row(H[0,w]^lm), (cols1,cols2,w)
    top = len(mid)
    with Solver(name='g3') as sol:
        def parity(bits,rhs):
            nonlocal top
            if not bits:
                if rhs:
                    sol.add_clause([])
                return
            a = bits[0]
            for b in bits[1:]:
                top += 1
                c = top
                for l in ([a,b,-c],[-a,-b,-c],[-a,b,c],[a,-b,c]):
                    sol.add_clause(l)
                a = c
            sol.add_clause([a if rhs else -a])
        for v in piv.values():
            parity([i+1 for i in range(len(mid)) if v>>i&1],0)
        parity(list(range(1,len(mid)+1)),(len(A)+len(B)+1)%2)
        for j in (0,1):
            for h in sorted({p[j] for p in mid}):
                sol.add_clause([i+1 for i,p in enumerate(mid) if p[j]==h])
        if not sol.solve():
            return "full middle/even size impossible",None
        ones = set(sol.get_model())
        M = {v for i,v in enumerate(mid) if i+1 in ones}
        S = ({(-v,-1,-h) for v,h in A}|{(v,1,h) for v,h in B}|
             {(-1,2,-1)}|{(v,0,h) for v,h in M})
        C = {z for x,z in M if x==-1}
        lm = (min(C)-max(L),max(C)-min(L))
        mt = ((-1-max(C))//2,(-1-min(C))//2)
        assert lm!=mt
        w = min(lm[0],mt[0]) if lm[0]!=mt[0] else max(lm[1],mt[1])
        u = (257,-w,1)
        levels = {257*x-w*y+z for x,y,z in S}
        assert len(levels)%2
        for w0 in W:
            bits = [i+1 for i,(x,z) in enumerate(mid) if x==-1 and
                    (z-w0 in L or z==-1-2*w0)]
            parity(bits,int(-1-3*w0 in L))
        assert not sol.solve()
        return "four-apex feasible; s=0 impossible",(cols1,cols2,
            hex(sum(1<<idx[p] for p in M)),sorted(L),sorted(C),len(S),u,len(levels))

p = outers()
results = Counter()
example = None
for A,B in sorted(p):
    status,data = trial(A,B)
    results[status] += 1
    if data is not None and example is None:
        example = data
print("k=1 distinct unequal reciprocal full-shadow outer pairs",len(p),dict(results))
print("first four-apex control: A,B,middle mask,L[-1],C[-1],N,u,m_S(u)",example)
```
