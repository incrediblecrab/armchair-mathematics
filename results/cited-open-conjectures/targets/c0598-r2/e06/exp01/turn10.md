```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
import numpy as np

C = (690,3333,2698,1332,2441,3593,3968,1109,602,357,234,118)
T = (0,0,0,118,118,2698,2698,3333,3333)
g, s = 12, 22
entrances = tuple(range(13,22))
R = (1 << 12) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def edge(A,i,j):
    A[i] |= 1 << j
    A[j] |= 1 << i

def board(types, isolate=False):
    A = list(C) + [0]*(1+len(types)+int(isolate))
    for x,t in enumerate(types,13):
        edge(A,g,x)
        for v in bits(t):
            edge(A,x,v)
    return A

def path6(A):
    def extend(path, available):
        if len(path)==6:
            return path
        v=path[-1]
        for j in bits(A[v]&available):
            p=extend(path+(j,),available&~A[v])
            if p is not None:
                return p
    full=(1<<len(A))-1
    for i in range(len(A)):
        p=extend((i,),full^(1<<i))
        if p is not None:
            return p

def connected(A):
    seen=front=1
    while front:
        fresh=0
        for i in bits(front):
            fresh |= A[i]
        front=fresh&~seen
        seen |= front
    return seen==(1<<len(A))-1

def fixedpoint(A, robber, k):
    n=len(A)
    N=[m|1<<i for i,m in enumerate(A)]
    moves=[list(bits(m)) for m in N]
    W=np.zeros((n,)*k,dtype=np.uint32)
    for axis in range(k):
        shape=[1]*k
        shape[axis]=n
        W |= np.array([m&robber for m in N],dtype=np.uint32).reshape(shape)
    while True:
        lost=W^np.uint32(robber)
        bad=lost.copy()
        for r in bits(robber):
            bad |= ((lost>>r)&1)*np.uint32(N[r]&robber)
        step=bad^np.uint32(robber)
        for axis in range(k):
            rows=step.swapaxes(0,axis)
            step=np.stack([np.bitwise_or.reduce(rows[js],axis=0) for js in moves]).swapaxes(0,axis)
        U=W|step
        if np.array_equal(U,W):
            return W
        W=U

# Recompute the pair constraints on the exceptional multiset.
# If two cops win here, the stationary g protects the same strategy
# in any completion, conditional on the robber being in C.
options={}
reasons=Counter()
for a,b in combinations_with_replacement(sorted(set(T)),2):
    opts=0
    for present in (0,1):
        A=board((a,b))
        if present:
            edge(A,13,14)
        if path6(A) is not None:
            reasons["induced P6"]+=1
        elif np.any(fixedpoint(A,R,2)==R):
            reasons["fixed-g win"]+=1
        else:
            opts |= 1<<present
            reasons["retained"]+=1
    options[a,b]=opts
print("Pair options (bit 0 absent, bit 1 present):",options,"outcomes:",dict(reasons))

base=board(T,True)
optional=[]
for i,j in combinations(range(9),2):
    o=options[T[i],T[j]]
    assert o!=0
    if o==2:
        edge(base,entrances[i],entrances[j])
    elif o==3:
        optional.append((entrances[i],entrances[j]))
optional += [(i,s) for i in entrances]
assert max(m.bit_count() for m in base)<=9
optional=[(i,j) for i,j in optional if max(base[i].bit_count(),base[j].bit_count())<9]
print("Forced base degrees:",[m.bit_count() for m in base],"remaining optional edges:",optional)

stats=Counter()
templates=Counter()
example=None
for mask in range(1<<len(optional)):
    A=base.copy()
    for i in bits(mask):
        edge(A,*optional[i])
    if max(z.bit_count() for z in A)!=9:
        continue
    stats["degree compatible"]+=1
    if not connected(A):
        continue
    stats["connected"]+=1
    p=path6(A)
    if p is not None:
        stats["induced P6"]+=1
        # Seek a witness uniform up to relabelling the empty entrances.
        e=next(bits(A[s]))
        x=16
        for i in bits(A[x]&R):
            for j in bits(A[i]&R&~A[x]):
                for k in bits(A[j]&R&~(A[x]|A[i]|1<<i)):
                    q=(s,e,x,i,j,k)
                    if len(set(q))==6 and all(
                        bool(A[u]>>v&1)==(b==a+1)
                        for (a,u),(b,v) in combinations(enumerate(q),2)):
                        break
                else:
                    continue
                break
            else:
                continue
            break
        else:
            raise AssertionError(("no uniform-form witness",mask,p))
        templates[(x,i,j,k)]+=1
        if example is None:
            example=q
        continue
    stats["P6-free"]+=1
    full=(1<<23)-1
    W=fixedpoint(A,full,3)
    triples=list(combinations_with_replacement(range(23),3))
    winning=sum(int(W[t])==full for t in triples)
    print("P6-free survivor edge list:",[(i,j) for i,j in combinations(range(23),2) if A[i]>>j&1])
    print("Unrestricted three-cop fixed point: winning initial triples",winning,"of",len(triples))
    if not winning:
        print("Evasion certificate in lexicographic triple order:",[full^int(W[t]) for t in triples])
    stats["three-cop wins" if winning else "counterexamples"]+=1
print("Exceptional 12+1 branch:",dict(stats))
print("Uniform P6 suffix counts:",dict(templates),"first full witness:",example)
```
