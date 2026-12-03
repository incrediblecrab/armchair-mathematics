```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

# Can a resistant 12-vertex component actually keep the stationary
# guard occupied? Test all entrance types jointly, not just separately.
CASES = [
[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(1,8),(1,10),(2,7),(2,9),(2,11),(3,4),(3,6),(3,7),(3,10),(4,8),(4,9),(4,11),(5,6),(5,9),(5,10),(5,11),(6,7),(6,9),(7,8),(7,11),(8,9),(8,10),(10,11)],
[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(1,10),(2,8),(2,9),(2,11),(3,4),(3,6),(3,9),(3,11),(4,7),(4,8),(4,10),(5,6),(5,8),(5,10),(5,11),(6,7),(6,9),(7,8),(7,11),(8,9),(9,10),(10,11)]
]

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def sub(A,m):
    vs=list(bits(m))
    return [sum(1<<j for j,w in enumerate(vs) if A[v]>>w&1) for v in vs]

def comps(A,m):
    while m:
        f=seen=m&-m
        while f:
            q=0
            for v in bits(f):
                q|=A[v]
            f=q&m&~seen
            seen|=f
        yield seen
        m^=seen

def dismantles(A,m):
    while m.bit_count()>1:
        for v in bits(m):
            if any(not (m&A[v]&~A[w]) for w in bits(m&A[v]&~(1<<v))):
                m^=1<<v
                break
        else:
            return False
    return True

def path6(A):
    def rec(v,depth,avail):
        if depth==6:
            return True
        return any(rec(w,depth+1,avail&~A[v]&~(1<<w)) for w in bits(avail&A[v]))
    full=(1<<len(A))-1
    return any(rec(v,1,full^(1<<v)) for v in range(len(A)))

def augment(A,ts,edges=()):
    # H, followed by g, followed by its neighbors with specified H-types.
    n=len(A)
    B=A[:]+[1<<i for i in range(n,n+1+len(ts))]
    def link(v,w):
        B[v]|=1<<w
        B[w]|=1<<v
    for j,t in enumerate(ts):
        w=n+1+j
        link(n,w)
        for v in bits(t):
            link(v,w)
    for i,j in edges:
        link(n+1+i,n+1+j)
    return B

def escapes2(A,domain):
    n=len(A)
    assert n<=32
    ns=[list(bits(m)) for m in A]
    init=np.array([domain&~m for m in A],dtype=np.uint32)
    init=init[:,None]&init[None,:]
    tabs=[]
    for off in range(0,n,8):
        tab=[0]*256
        for b in range(1,256):
            v=off+(b&-b).bit_length()-1
            tab[b]=tab[b&(b-1)]|(A[v] if v<n else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    s=init
    while np.all(s):
        d=np.zeros_like(s)
        for i,tab in enumerate(tabs):
            d|=tab[(s>>(8*i))&255]
        d=np.stack([np.bitwise_and.reduce(d[l],axis=0) for l in ns])
        d=np.stack([np.bitwise_and.reduce(d[:,l],axis=1) for l in ns],axis=1)
        t=init&d
        if np.array_equal(s,t):
            return True
        s=t
    return False

def inspect(edges):
    n=12
    full=(1<<n)-1
    A=[1<<i for i in range(n)]
    for u,v in edges:
        A[u]|=1<<v
        A[v]|=1<<u
    assert not path6(A) and escapes2(A,full)
    types=[]
    ok=0
    for t in range(1,1<<n):
        B=augment(A,[t])
        if path6(B):
            continue
        ok+=1
        if all(dismantles(A,m) for m in comps(A,full^t)):
            continue
        if escapes2(B,full):
            types.append(t)
    print("admissible types",ok,"resistant types as sets",[list(bits(t)) for t in types],flush=True)

    # In a genuinely hard component *every* entrance and every pair of
    # entrances must resist. Any other vertices can be ignored by the cops.
    allowed={}
    pairstats=Counter()
    for i,j in combinations_with_replacement(range(len(types)),2):
        flags=0
        for e in (0,1):
            B=augment(A,[types[i],types[j]],[(0,1)] if e else [])
            if path6(B):
                pairstats["P6"]+=1
            elif not escapes2(B,full):
                pairstats["mobile capture"]+=1
            else:
                flags|=1<<e
                pairstats["compatible"]+=1
        allowed[i,j]=flags
    print("unordered type-pair/edge cases including repeated types",dict(pairstats),
          "diagonal flags",[allowed[i,i] for i in range(len(types))],flush=True)

    def supports(s):
        return all(allowed[i,j] for i,j in combinations(bits(s),2))

    # Process every possible support (set of distinct types). Repeats
    # do not change the internal boundary U = union of all entrance types.
    hist=Counter()
    hard=[]
    maxcert=[]
    two_cache={}
    def two(m):
        if m not in two_cache:
            two_cache[m]=not escapes2(sub(A,m),(1<<m.bit_count())-1)
        return two_cache[m]
    for s in range(1,1<<len(types)):
        if not supports(s):
            continue
        I=list(bits(s))
        U=0
        for i in I:
            U|=types[i]
        # While g is still occupied, install one or two replacement
        # guards. Once they cover U on the H side, the robber cannot
        # get to *any* entrance; release g to join the mobile cops.
        opts=[("H"+str(v),A[v]) for v in range(n)]
        opts.extend(("b"+str(i),types[i]) for i in I)
        cert=None
        for name,m in opts:
            if not (U&~m) and all(two(c) for c in comps(A,full&~m)):
                cert=(name,)
                break
        if cert is None:
            for (name,m),(name2,m2) in combinations(opts,2):
                cov=m|m2
                if not (U&~cov) and all(dismantles(A,c) for c in comps(A,full&~cov)):
                    cert=(name,name2)
                    break
        hist[(len(I),"release"+str(len(cert)) if cert else "unresolved")]+=1
        if cert is None:
            hard.append(I)
        if all(not supports(s|(1<<i)) for i in range(len(types)) if not (s>>i&1)):
            maxcert.append((I,list(bits(U)),cert))
    print("support outcomes",sorted(hist.items()),"maximal supports (indices, union, certificate)",
          maxcert,"unresolved",hard,flush=True)

for k,E in enumerate(CASES,1):
    print("residual",k,flush=True)
    inspect(E)
```
