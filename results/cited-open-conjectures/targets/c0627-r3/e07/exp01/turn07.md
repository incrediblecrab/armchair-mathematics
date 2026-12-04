```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
ALL = (1 << 64) - 1
LOW = [sum(1 << x for x in range(64) if not x & (1 << j)) for j in range(6)]
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def shift(s,x):
    if s == 0 or s == ALL:
        return s
    while x:
        b = x & -x
        l = LOW[b.bit_length()-1]
        s = ((s & l) << b) | ((s & (ALL ^ l)) >> b)
        x ^= b
    return s
def checktime():
    if monotonic()-start > 268:
        raise TimeoutError
def guaranteed(n):
    return n//4-1 if n>=20 and n%4==0 else max(0,(n-8+3)//4)

# Translating all equal-pair labels by one vector is harmless:
# a tested selection uses even numbers of each kind of pair.
# With <=8 pair positions, distinct labels are an affine frame or
# have a unique even affine dependence, of size 6 or 8. Enumerate
# normalized frames to check this rather than presupposing it.
def roots(m):
    R = {}
    for rep in (1,2,3):
        n = m-rep+1
        for r in range(1,min(6,n-1)+1):
            if comb(n,2) > 2**r-1:
                continue
            frame = [0]+[1<<i for i in range(r)]
            for ext in combinations(sorted(set(range(1<<r))-set(frame)),n-r-1):
                S = frame+list(ext)
                if len({x^y for x,y in combinations(S,2)})!=comb(n,2):
                    continue
                assert len(ext)<=1
                circuit = set()
                if ext:
                    v=ext[0]
                    circuit={v}|{1<<i for i in range(r) if v&(1<<i)}
                    if len(circuit)%2: circuit.add(0)
                for z in S if rep>1 else [0]:
                    key=(rep,r,len(circuit),z in circuit if rep>1 else False)
                    if key not in R:
                        R[key]=(tuple(S+[z]*(rep-1)),r,circuit)
    return R

def linear_group(A,r,circuit):
    S=sorted(set(A))
    cells={}
    for v in S:
        cells.setdefault((A.count(v),v in circuit),[]).append(v)
    gens=[]
    for cell in cells.values():
        for a,b in zip(cell,cell[1:]):
            def f(x): return b if x==a else a if x==b else x
            g=[0]
            for i in range(6):
                col=f(1<<i)^f(0) if i<r else 1<<i
                g += [x^col for x in g]
            assert all(g[x]^f(0)==f(x) for x in S)
            gens.append(Permutation(g))
    for j in range(r,6):
        for i in range(6):
            if i!=j:
                gens.append(Permutation([x^((1<<i) if x&(1<<j) else 0)
                                         for x in range(64)]))
    return PermutationGroup(gens or [Permutation(list(range(64)))])

@lru_cache(maxsize=40000)
def even_layers(A,C):
    # Unit weights for equal pairs; weight two for an outside quartet.
    D=[1]+[0]*20
    for v,w in [(v,1) for v in A]+[(v,2) for v in C]:
        for k in range(20,w-1,-1):
            D[k] |= shift(D[k-w],v)
    return tuple(D)

nodes=0
def can_match(A,C,d,h):
    global nodes
    D=even_layers(A,C)
    T=[]
    for j in range(h+1):
        block=0
        if not j%2:
            for w in (4,12,20):
                if w>=j:
                    block |= D[w-j]
            if j%4==2:
                block=shift(block,d)
        T.append(ALL^block)
    if not T[0]&1:
        return False

    # L[j] contains the XORs allowed for j additional selected
    # positions, after every subset of the prefix has been tested.
    def take(L,x):
        return [v & shift(w,x) for v,w in zip(L,L[1:])]
    def search(L,candidates,k):
        global nodes
        nodes+=1
        if nodes%16384==0: checktime()
        candidates &= L[1]
        if k==1:
            return bool(candidates)
        if candidates.bit_count()<k or (L[2]&~1).bit_count()<comb(k,2):
            return False
        while candidates.bit_count()>=k:
            b=candidates & -candidates
            candidates ^= b
            if search(take(L,b.bit_length()-1),candidates,k-1):
                return True
        return False

    # Four equal-direction pairs with high labels XORing to zero
    # are forbidden. Thus at most one site repeats, at most thrice.
    # Translate that repeated label (or any label) to zero.
    L=T
    for rep in (1,2,3):
        if not L[1]&1:
            break
        L=take(L,0)
        if h-rep+1<=9 and search(L,ALL^1,h-rep):
            return True
    return False

def feasible(A,d,h,u,G):
    @lru_cache(None)
    def possible(C):
        return can_match(A,C,d,h)
    def rec(C,H):
        checktime()
        if not possible(tuple(sorted(C))): return False
        if len(C)==u: return True
        # The quartet labels must be distinct. Order is unrestricted;
        # use one next label from every pointwise-stabilizer orbit.
        reps=sorted(min(o) for o in H.orbits() if o.isdisjoint(C))
        return any(rec(C+(c,),H.stabilizer(c) if len(C)+1<u else H)
                   for c in reps)
    return rec((),G)

# For each linear subspace, residual pairs in equal cosets give a
# lower bound on the sum of its directional matching capacities.
spaces={frozenset([0])}
front=spaces.copy()
while front:
    more=set()
    for H in front:
        for x in range(1,64):
            if x not in H:
                more.add(H|frozenset(v^x for v in H))
    front=more-spaces
    spaces |= front
cuts=sorted([tuple(x for x in H if x) for H in spaces if len(H)>1],
            key=lambda H:-len(H))
def cut(U,n):
    for H in cuts:
        c=64//(len(H)+1)
        q,r=divmod(n,c)
        need=c*comb(q,2)+r*q
        got=sum(U[d] for d in H)
        if got<need:
            return (len(H)+1,got,need)
    return None

try:
    for m in (8,7,6,5):
        n=42-2*m
        results=Counter()
        for key,(A,r,circuit) in sorted(roots(m).items()):
            checktime()
            G=linear_group(A,r,circuit)
            orbs=[sorted(o) for o in G.orbits() if 0 not in o]
            cap=9 if m//2+guaranteed(n-20)>=4 else 10
            U=[0]+[cap]*63
            failure=None
            for h in range(cap,2,-1):
                u=guaranteed(n-2*h)
                for orb in orbs:
                    d=orb[0]
                    if U[d]<h: continue
                    # If a larger matching was already feasible with
                    # at least this many outside quartets, skip nothing
                    # here: u can increase as h decreases.
                    if not feasible(A,d,h,u,G.stabilizer(d)):
                        for v in orb: U[v]=h-1
                failure=cut(U,n)
                if failure: break
            sig=tuple(sorted(Counter(U[1:]).items()))
            results["excluded" if failure else "open"]+=1
            print("m",m,"affine pair root",key,"A",A,"direction caps",sig,
                  "violated cut (subspace order,capacity,required)",failure,
                  "nodes",nodes,"sec",round(monotonic()-start,1),flush=True)
        print("m",m,"totals",dict(results),flush=True)
        even_layers.cache_clear()
except TimeoutError:
    print("Incomplete next root: m",m,"root",key,"h",h,"d",d,
          "completed roots above are exact; nodes",nodes,flush=True)
```
