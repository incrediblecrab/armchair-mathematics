```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

M = [
    (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
]
cases = [
    (0,64,[234,597,725,746,3968,4032,4330,4693,4821,4842,8064,8128]),
    (0,85,[597,725,4330,4693,4821,4842,8064,8128]),
    (0,91,[234,597,725,746,8064,8128]),
    (0,192,[234,597,725,746,3968,4032,4330,4693,4821,4842,8064,8128]),
    (0,213,[597,725,4330,4693,4821,4842,8064,8128]),
    (0,234,[234,746,4330,4693,4821,4842,8064,8128]),
    (0,347,[234,597,725,746,8064,8128]),
    (0,704,[234,597,725,746,3968,4032,4330,4693,4821,4842,8064,8128]),
    (0,725,[597,725,4330,4693,4821,4842,8064,8128]),
    (1,85,[85,4181]),
    (1,118,[85,106,420,1554,6792,7425]),
    (1,660,[85,420,1554,2696,4202,7425]),
    (1,683,[106,420,1554,2696,4181,7425]),
]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def grow(A,s):
    return tuple(a | (((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def build(R,ss):
    n = len(R)
    A = list(R)+[0]*(len(ss)+1)
    for x,s in enumerate(ss,n+1):
        edge(A,n,x)
        for i in bits(s): edge(A,x,i)
    return A

def paths(L,H,k):
    # All consecutive edges forced; all nonconsecutive edges impossible.
    def go(p,blocked):
        if len(p)==k:
            if p[0]<p[-1]: yield p
            return
        i=p[-1]
        for j in bits(L[i]&~blocked):
            yield from go(p+(j,),blocked|H[i]|(1<<i))
    for i in range(len(L)):
        yield from go((i,),1<<i)

def comps(A,s):
    while s:
        todo=s&-s
        c=0
        while todo:
            b=todo&-todo
            c|=b
            todo=(todo-b)|(A[b.bit_length()-1]&s&~c)
        yield c
        s &= ~c

def trap(L,H,U,k):
    n=len(L)
    cl=[a|1<<i for i,a in enumerate(L)]
    safe=np.array([U&~a for a in cl],dtype=np.int32)
    T=np.full((n,)*k,U,dtype=np.int32)
    for j in range(k):
        shape=[1]*k
        shape[j]=n
        T &= safe.reshape(shape)
    moves=[list(bits(a)) for a in cl]
    w=max(map(len,moves))
    ix=np.array([m+[m[0]]*(w-len(m)) for m in moves],dtype=np.intp)
    tabs=[]
    for lo in range(0,U.bit_length(),4):
        t=[0]*16
        for s in range(1,16):
            b=s&-s
            i=lo+b.bit_length()-1
            t[s]=t[s-b]|(((H[i]|1<<i)&U) if i<n else 0)
        tabs.append(np.array(t,dtype=np.int32))
    while T.all():
        Q=np.zeros_like(T)
        for j,t in enumerate(tabs): Q |= t[(T>>(4*j))&15]
        for j in range(k):
            Q=np.moveaxis(Q,j,0)
            Q=np.bitwise_and.reduce(Q[ix],axis=1)
            Q=np.moveaxis(Q,0,j)
        W=T&Q
        if np.array_equal(T,W): return T
        T=W
    return None

def obstruction(L,H):
    n=len(L)
    full=(1<<n)-1
    work=set()
    for h in range(n):
        certain=full&~(H[h]|1<<h)
        for U in comps(H,full&~(L[h]|1<<h)):
            if U&certain:
                if U.bit_count()<10: return "small_component"
                work.add(U)
    for U in sorted(work,key=int.bit_count):
        if trap(L,H,U,2) is None: return "clearable_component"
    if any(not (H[i]&~(L[j]|1<<j|1<<i))
           for i in range(n) for j in range(n) if i!=j):
        return "projection_to_vertex"
    return None

def check(L,H,ledger):
    if any(a.bit_count()>9 for a in L):
        ledger["forced_degree"]+=1
        return
    H=H[:]
    for i,a in enumerate(L):
        if a.bit_count()==9:
            for j in list(bits(H[i]&~a)):
                H[i]&=~(1<<j)
                H[j]&=~(1<<i)
    reason=obstruction(L,H)
    if reason:
        ledger[reason]+=1
        return
    if next(paths(L,H,6),None):
        ledger["forced_P6"]+=1
        return
    optional=[(i,j) for i in range(14,23) for j in bits(H[i]&~L[i]) if j>i]
    if not optional:
        ledger["unrestricted_checks"]+=1
        T=trap(L,L,(1<<23)-1,3)
        if T is not None:
            print("CANDIDATE",tuple(L),"P5",sum(1 for _ in paths(L,L,5)),
                  "P6",sum(1 for _ in paths(L,L,6)),
                  "ordered placements",T.size,"least safe-start count",
                  min(int(v).bit_count() for v in T.flat),flush=True)
        return
    ledger["split"]+=1
    i,j=max(optional,key=lambda e:sum(L[t].bit_count() for t in e))
    A=L[:]
    edge(A,i,j)
    check(A,H,ledger)
    B=H[:]
    B[i]&=~(1<<j)
    B[j]&=~(1<<i)
    check(L,B,ledger)

total=Counter()
for base,t,S in cases:
    R=grow(M[base],t)
    cap=[9-a.bit_count() for a in R]
    ledger=Counter(multisets=comb(len(S)+8,9))
    # A short independently checkable exclusion: every row costs at least
    # m incidences in Z, but the remaining total capacity in Z is <9m.
    witness=None
    for z in sorted(range(1,8192),key=int.bit_count):
        m=min((s&z).bit_count() for s in S)
        c=sum(cap[i] for i in bits(z))
        if c<9*m:
            witness=(tuple(bits(z)),c,m)
            break
    if witness:
        ledger["capacity_excludes_all"]=1
    else:
        pair={}
        for a,b in combinations_with_replacement(S,2):
            A=build(R,(a,b))
            opts=0
            for e in (0,1):
                if e: edge(A,14,15)
                if (max(map(int.bit_count,A))<=9 and next(paths(A,A,6),None) is None
                        and trap(A,A,8191,2) is not None):
                    opts|=1<<e
            pair[a,b]=opts
        for ss in combinations_with_replacement(S,9):
            L=build(R,ss)
            if max(map(int.bit_count,L))>9: continue
            ledger["cap_feasible"]+=1
            H=L[:]
            for i,j in combinations(range(9),2):
                opts=pair[ss[i],ss[j]]
                if not opts: break
                if opts&2: edge(H,14+i,14+j)
                if opts==2: edge(L,14+i,14+j)
            else:
                ledger["pair_feasible"]+=1
                check(L,H,ledger)
    print("base[0],extension",R[0]&4095,t,"capacity certificate (Z,slots,min per row)",
          witness,"ledger",dict(ledger),flush=True)
    total.update(ledger)
print("Delta=9 |R|=13; 83 residual types with a 12-vertex 3-cop parent:",
      "70 already had no nonempty row; remaining 13:",dict(total))
```
