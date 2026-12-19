```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import base64, time, zlib
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

R=tuple(int(x,16) for x in "5aa 1305 1c0a a95 1328 1c11 1f80 1049 853 45a 265 16c f6".split())
n=len(R)
d=8
N=22
g=21
end=time.monotonic()+272

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(H,A):
    return tuple(s|((A>>i&1)<<len(H)) for i,s in enumerate(H))+(A,)

def paths(H,k):
    def grow(p,av):
        if len(p)==k:
            yield p
            return
        i=p[-1]
        for j in bits(H[i]&av):
            yield from grow(p+(j,),av&~(H[i]|1<<j))
    for i in range(len(H)):
        yield from grow((i,),((1<<len(H))-1)^(1<<i))

def entrance_masks(H):
    n=len(H)
    allsets=(1<<(1<<n))-1
    yes=[(allsets//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    forbidden=set()
    for k in (3,4,5):
        for p in paths(H,k):
            S=sum(1<<v for v in p)
            first=1<<p[0]
            if k>=4:
                forbidden.add((S,first))
            outside=((1<<n)-1)^S
            for v in p:
                outside&=~H[v]
            if k==4:
                for w in bits(outside):
                    forbidden.add((S|1<<w,first|1<<w))
            if k==3:
                for w in bits(outside):
                    for z in bits(H[w]&outside):
                        forbidden.add((S|1<<w|1<<z,first|1<<w))
    ok=allsets
    for S,P in forbidden:
        block=allsets
        for v in bits(P):
            block&=yes[v]
        for v in bits(S^P):
            block&=~yes[v]
        ok&=~block
    return list(bits(ok))

def game(H,rc,k):
    U=(1<<rc)-1
    closed=[a|1<<i for i,a in enumerate(H)]
    dest=[list(bits(m)) for m in closed]
    v=np.array([U&~a for a in closed],dtype=np.uint32)
    shape=(len(H),)*k
    safe=np.full(shape,U,dtype=np.uint32)
    for j in range(k):
        safe&=v.reshape((1,)*j+(-1,)+(1,)*(k-j-1))
    E=safe.copy()
    t=1
    while True:
        opening=np.argwhere(E==0)
        if len(opening):
            return t,tuple(map(int,opening[0])),None
        F=np.zeros_like(E)
        for i in range(rc):
            F|=np.where((E&(1<<i))!=0,np.uint32(closed[i]&U),np.uint32(0))
        for j in range(k):
            T=np.moveaxis(F,j,0)
            F=np.moveaxis(np.stack([np.bitwise_and.reduce(T[m],axis=0) for m in dest]),0,j)
        F&=safe
        if np.array_equal(F,E):
            return 0,None,E
        E=F
        t+=1

def c6(H):
    for p in paths(H,5):
        v=H[p[0]]&H[p[-1]]
        for x in p[1:-1]:
            v&=~H[x]
        v&=~sum(1<<i for i in p)
        if v:
            return p+(next(bits(v)),)
    return None

def basegraph(L):
    H=R
    for A in L:
        H=add(H,A)
    return add(H,((1<<len(L))-1)<<n)

def edges_added(H,edges):
    J=list(H)
    for i,j in edges:
        J[i]|=1<<j
        J[j]|=1<<i
    return tuple(J)

assert all(R[i]>>j&1==R[j]>>i&1 for i in range(n) for j in range(n))
assert next(paths(R,6),None) is None
rtime,_,ev=game(R,n,2)
assert not rtime
print("R: two-cop evasion counts (min, max safe starts over ordered pairs; total):",
      min(int(x).bit_count() for x in ev.flat),max(int(x).bit_count() for x in ev.flat),
      sum(int(x).bit_count() for x in ev.flat))
good=[]
single=Counter()
for A in entrance_masks(R):
    if not 0<A.bit_count()<d or any(R[i].bit_count()>=d for i in bits(A)):
        continue
    H=basegraph((A,))
    assert next(paths(H,6),None) is None
    t,_,_=game(H,n,2)
    single[t]+=1
    if not t:
        good.append(A)
print("Single-entrance capture times (0=evasion):",dict(single))
print("All resistant types, hexadecimal:",[hex(A) for A in good],flush=True)

pairs={}
for i,A in enumerate(good):
    for B in good[i:]:
        H=basegraph((A,B))
        pairs[A,B]=tuple(e for e in (0,1)
                         if next(paths(edges_added(H,[(n,n+1)] if e else []),6),None) is None)
print("Type pairs by allowed inter-entrance edges:",Counter(pairs.values()),flush=True)

stage=Counter()
stats=Counter()
triplewins=Counter()
fullpairs=list(combinations(range(n,g),2))
def complete(L,H):
    V=IDPool()
    one=V.id("true")
    cnf=[[one]]
    free={}
    def atom(i,j):
        i,j=sorted((i,j))
        if n<=i<j<g:
            return free[i,j]
        return one if H[i]>>j&1 else -one
    for i,j in fullpairs:
        x=V.id((i,j))
        free[i,j]=x
        allowed=pairs[L[i-n],L[j-n]]
        if len(allowed)==1:
            cnf.append([x if allowed[0] else -x])
    for i in range(n,g):
        lits=[atom(i,j) for j in range(n,g) if i!=j]
        cap=d-1-L[i-n].bit_count()
        if cap<len(lits):
            cnf.extend(CardEnc.atmost(lits,cap,vpool=V,encoding=EncType.seqcounter).clauses)
    for i in range(N):
        for j in range(N):
            if i==j:
                continue
            witnesses=[]
            for w in range(N):
                if w in (i,j):
                    continue
                a,b=atom(i,w),-atom(j,w)
                if -one in (a,b):
                    continue
                if a==b==one:
                    witnesses=[one]
                    break
                if one in (a,b):
                    witnesses.append(b if a==one else a)
                else:
                    z=V.id(("w",i,j,w))
                    cnf.extend([[-z,a],[-z,b]])
                    witnesses.append(z)
            if one not in witnesses:
                cnf.append(witnesses)
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        while time.monotonic()<end:
            if not sol.solve():
                return True
            assignment=set(sol.get_model())
            on=[ij for ij,x in free.items() if x in assignment]
            J=edges_added(H,on)
            stats["SAT models"]+=1
            path=next(paths(J,6),None)
            if path:
                mask=set(path)
                sol.add_clause([(-x if x in assignment else x) for (i,j),x in free.items()
                                if i in mask and j in mask])
                stats["P6 clauses"]+=1
                continue
            stats["P6-free models tested"]+=1
            hole=c6(J)
            if not hole:
                stats["no C6"]+=1
            else:
                guarded,_,_=game(J,n,2)
                if guarded:
                    essential=list(on)
                    for e in on:
                        reduced=[x for x in essential if x!=e]
                        if game(edges_added(H,reduced),n,2)[0]:
                            essential=reduced
                    sol.add_clause([-free[e] for e in essential])
                    stats["guarded winning subsets"]+=1
                    continue
                t,opening,E=game(J,N,3)
                triplewins[t]+=1
                if t==0:
                    cert=[int(E[a]) for a in combinations_with_replacement(range(N),3)]
                    assert all(cert)
                    print("COUNTEREXAMPLE edges:",[(i,j) for i in range(N) for j in bits(J[i]) if j>i])
                    print("Induced C6:",hole,"induced P6 count:",sum(1 for _ in paths(J,6)))
                    print("Evasion masks: lexicographic unordered triples with repeats; uint32 little-endian,"
                          " zlib then base64:",
                          base64.b64encode(zlib.compress(np.array(cert,dtype="<u4").tobytes())).decode(),flush=True)
                    return False
            sol.add_clause([-x if x in assignment else x for x in free.values()])
    return False

done=True
for L in combinations_with_replacement(good,d):
    stage["all multisets"]+=1
    if any(R[i].bit_count()+sum(A>>i&1 for A in L)>d for i in range(n)):
        continue
    stage["degree-feasible"]+=1
    H=basegraph(L)
    if any(i!=j and not H[i]&~(H[j]|1<<j) for i in range(n) for j in range(n)):
        continue
    stage["residual folds split"]+=1
    if any(not pairs[A,B] for A,B in combinations(L,2)):
        continue
    stage["pair-compatible"]+=1
    if game(H,n,2)[0]:
        continue
    stage["guard-resistant with no entrance edges"]+=1
    if not complete(L,H):
        done=False
        break
print("Exhausted all multiset completions for this R:",done,dict(stage),dict(stats),
      "unrestricted three-cop outcomes by turns:",dict(triplewins),flush=True)
```
