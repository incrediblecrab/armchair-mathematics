```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def components(A,m):
    while m:
        seen = q = m & -m
        while q:
            b = q & -q
            q ^= b
            new = A[b.bit_length()-1] & m & ~seen
            q |= new
            seen |= new
        yield seen
        m ^= seen

def resistant(C,m):
    while m & (m-1):
        for v in bits(m):
            nv = C[v] & m
            if any(not (nv & ~C[u]) for u in bits(nv & ~(1<<v))):
                m ^= 1<<v
                break
        else:
            return True
    return False

# An exact phase seed for the same four prescribed rings. The quotient is
# a Petersen graph: hexagon 0..5, spokes 6+i at i and i+3, hub 9.
qedges = {tuple(sorted((i,(i+1)%6))) for i in range(6)}
for i in range(3):
    qedges.update([(i,6+i),(i+3,6+i),(6+i,9)])
fibre = list(range(6)) + [9,8,9,8] + [6]*5 + [7]*6
A = [0]*21
for i,j in combinations(range(21),2):
    if (tuple(sorted((fibre[i],fibre[j]))) in qedges or
        (10<=i<j<15 and j-i in (1,4)) or
        (15<=i<j<21 and j-i in (1,5))):
        A[i] |= 1<<j
        A[j] |= 1<<i

def check_template(A):
    n=len(A)
    assert next(components(A,(1<<n)-1))==(1<<n)-1
    rings=[list(range(6)),list(range(6,10)),list(range(10,15)),list(range(15,21))]
    for B in rings:
        mask=sum(1<<v for v in B)
        for i,v in enumerate(B):
            assert A[v]&mask == (1<<B[i-1]) | (1<<B[(i+1)%len(B)])
    for i,B in enumerate(rings[1:]):
        assert not ((A[i]|A[i+3]) & sum(1<<v for v in B))
    assert all(not A[v]>>v&1 for v in range(n))
    assert all((A[v]>>w&1)==(A[w]>>v&1) for v,w in combinations(range(n),2))

def six_count(A):
    ans=0
    for t in combinations(range(len(A)),6):
        m=sum(1<<x for x in t)
        if sorted((A[x]&m).bit_count() for x in t)==[1,1,2,2,2,2]:
            ans += (next(components(A,m))==m)
    return ans

def sieve(A):
    n=len(A)
    C=[m|1<<i for i,m in enumerate(A)]
    F=(1<<n)-1
    dom=sum((C[i]|C[j]|C[k])==F for i,j,k in combinations(range(n),3))
    fails=[]
    for i,j in combinations(range(n),2):
        R=F & ~(C[i]|C[j])
        if not any(resistant(C,m) for m in components(A,R)):
            fails.append((i,j))
    return dom,fails

def game(A,k):
    n=len(A)
    C=[m|1<<v for v,m in enumerate(A)]
    F=(1<<n)-1
    shape=(n,)*k
    safe=np.full(shape,F,dtype=np.uint32)
    for d in range(k):
        dims=[1]*k
        dims[d]=n
        safe &= np.array([F^m for m in C],dtype=np.uint32).reshape(dims)
    tab=[]
    for i in range(0,n,8):
        t=[0]*256
        for j in range(1,256):
            v=i+(j&-j).bit_length()-1
            t[j]=t[j&(j-1)] | (C[v] if v<n else 0)
        tab.append(np.array(t,dtype=np.uint32))
    W=safe
    first=None
    h=1
    while True:
        if first is None and np.any(W==0):
            first=(h,tuple(map(int,np.argwhere(W==0)[0])))
        H=np.zeros(shape,dtype=np.uint32)
        for j,t in enumerate(tab):
            H |= t[(W>>(8*j))&255]
        for d in range(k):
            M=np.moveaxis(H,d,0)
            U=np.empty_like(M)
            for i in range(n):
                U[i]=np.bitwise_and.reduce(M[list(bits(C[i]))],axis=0)
            H=np.moveaxis(U,0,d)
        V=H & safe
        if np.array_equal(V,W):
            return first,sum(bool(W[t]) for t in combinations_with_replacement(range(n),k))
        assert np.all((V&W)==V)
        W=V
        h+=1

def extend_by_twins(t):
    old=list(range(21))+list(t)
    return [sum(1<<j for j,y in enumerate(old) if A[x]>>y&1) for x in old]

check_template(A)
p6=six_count(A)
assert p6==0
dom,fails=sieve(A)
print("SEED21 hex",*[format(m,'x') for m in A],"P6",p6,
      "dom_triples",dom,"failed_guard_pairs",fails,"games_2_3",
      [game(A,k) for k in (2,3)],flush=True)

# Exact table of ALL possible rows from a single new vertex to this seed.
# Removing that vertex from a P6 must leave either one path or two paths.
bad=[[] for _ in A]
for t in combinations(range(21),5):
    m=sum(1<<v for v in t)
    parts=list(components(A,m))
    if len(parts)>2:
        continue
    ends=[]
    for B in parts:
        deg=[((A[v]&B).bit_count(),v) for v in bits(B)]
        if any(d>2 for d,v in deg) or sum(d for d,v in deg)!=2*(len(deg)-1):
            break
        ends.append([v for d,v in deg if d<2])
    else:
        for p in product(*ends):
            bad[t[-1]].append((m,sum(1<<v for v in p)))
rows=np.array([0],dtype=np.uint32)
for v,clauses in enumerate(bad):
    rows=np.concatenate((rows,rows|(1<<v)))
    for m,pattern in clauses:
        rows=rows[(rows&m)!=pattern]
assert set(A)<=set(map(int,rows))
print("ALL_SINGLE_VERTEX_EXTENSIONS p6_pattern_clauses",sum(map(len,bad)),
      "admissible_rows",len(rows),"by_degree",sorted(Counter(int(x).bit_count() for x in rows).items()),
      flush=True)

# A finite slice of order-24 completions: attach three false twins, allowing
# coincident types. Each trial is a completion of the original 24-vertex SAT
# template; no claim that these are all possible rows for its three extras.
hist=Counter()
best=1000
examples=[]
for t in combinations_with_replacement(range(21),3):
    B=extend_by_twins(t)
    dom,f=sieve(B)
    hist[(bool(dom),len(f))]+=1
    if not dom and len(f)<=best:
        if len(f)<best:
            best=len(f)
            examples=[]
        examples.append(t)
print("TWIN_COMPLETIONS labeled_type_multisets",sum(hist.values()),
      "with_dom_triple",sum(v for (d,k),v in hist.items() if d),
      "without_dom_triple_by_number_failed",sorted((k,v) for (d,k),v in hist.items() if not d),
      flush=True)
B=extend_by_twins(examples[0])
check_template(B)
p6=six_count(B)
assert p6==0
print("BEST24 twin_sources",examples[0],"tied_completions",len(examples),
      "P6",p6,"dom_triples_and_failed_pairs",sieve(B),
      "games_2_3",[game(B,k) for k in (2,3)],flush=True)
```
