```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import time

# Order-unbounded relaxation. A robber outside a tracked H is represented by
# its entire neighborhood in H. Distinct outside replies need adjacent-type
# compatibility; a pass is always an available reply of the SAME type.
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

def seed(mask):
    A=[0]*8
    for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(6,1),(6,4),(7,2),(7,4)]+[
            e for h,e in enumerate([(5,6),(5,7),(6,7)]) if mask>>h&1]:
        A[i]|=1<<j
        A[j]|=1<<i
    return tuple(A)

def add(A,m):
    n=len(A)
    return tuple(a|((m>>j&1)<<n) for j,a in enumerate(A))+(m,)

# For each graph on s and four specified vertices, tabulate exactly which
# four adjacencies of a fresh vertex (missing s) complete an induced P6.
P5=list(combinations(range(5),2))
P6=list(combinations(range(6),2))
forbid={}
paths=set()
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=set(tuple(sorted(ab)) for ab in zip(p,p[1:]))
    paths.add(sum(1<<j for j,ab in enumerate(P6) if ab in e))
    if (0,5) not in e:
        g=sum(1<<j for j,ab in enumerate(P5) if ab in e)
        f=sum(1<<(j-1) for j in range(1,5) if (j,5) in e)
        forbid.setdefault(g,set()).add(f)

def sig(A,w,p):
    return sum(1<<j for j,(a,b) in enumerate(p) if A[w[a]]>>w[b]&1)

def bad(A):
    return next((w for t in combinations(range(1,len(A)),5)
                 if sig(A,w:=(0,)+t,P6) in paths),None)

def valid_types(A,pool):
    n=len(A)
    # Candidates are indexed by neighborhood mask/2; bit-parallel filtering.
    U=sum(1<<(m>>1) for m in pool)
    one=[0]+[int.from_bytes(b'', 'little') for _ in range(n-1)]
    for v in range(1,n):
        stride=1<<(v-1)
        one[v]=sum(((1<<stride)-1)<<i for i in range(stride,1<<(n-1),2*stride))
    for w in combinations(range(1,n),4):
        for f in forbid.get(sig(A,(0,)+w,P5),()):
            x=U
            for j,v in enumerate(w):
                x &= one[v] if f>>j&1 else ~one[v]
            U ^= x
    return [2*i for i in bits(U)]

def pair_rules(A,T):
    # Forbid only paths that contain s AND both fresh vertices. The
    # last fresh vertex's neighbors in the other four nonmarkers consist
    # of three ordinary bits and the chosen adjacency e to the first.
    n=len(A)
    allT=(1<<len(T))-1
    V=[sum(1<<j for j,m in enumerate(T) if m>>v&1) for v in range(n)]
    rules=[]
    for w in combinations(range(1,n),3):
        classes=[]
        for f in range(8):
            x=allT
            for j,v in enumerate(w): x &= V[v] if f>>j&1 else ~V[v]
            classes.append(x)
        rules.append((w,classes))
    compat=[]
    for i,m in enumerate(T):
        B=add(A,m)
        ok=[allT,allT]
        for w,classes in rules:
            for f in forbid.get(sig(B,(0,)+w+(n,),P5),()):
                ok[f>>3] &= ~classes[f&7]
        compat.append(tuple(ok))
    return compat

req=((1,2,4),(2,3,6),(1,3,7))
def abstraction(A,T,compat):
    n=len(A)
    N=n+len(T)
    cl=[a|1<<j for j,a in enumerate(A)]
    U=((1<<N)-1)&~35
    for j in range(n):
        cl[j] |= sum(1<<(n+i) for i,m in enumerate(T) if m>>j&1)
    cl.extend(m|((ok[1]|1<<i)<<n) for i,(m,ok) in enumerate(zip(T,compat)))
    C=list(combinations_with_replacement(range(1,n),2))
    ix={c:i for i,c in enumerate(C)}
    bm=(1<<n)-2
    moves=[sorted({ix[min(x,y),max(x,y)] for x in bits(cl[a]&bm)
                  for y in bits(cl[b]&bm)}) for a,b in C]
    rows=[U&~(cl[a]|cl[b]) for a,b in C]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in rows))
        supports=[]
        for x in rows:
            t=0
            for v in bits(x): t |= cl[v]
            supports.append(t)
        new=[]
        for x,ds in zip(rows,moves):
            for d in ds: x &= supports[d]
            new.append(x)
        if new==rows: break
        rows=new
    required=tuple(bool(rows[ix[a,b]]>>r&1) for a,b,r in req)
    return all(required),required,hist

for mask in range(8):
    A=seed(mask)
    if (w:=bad(A)) is not None:
        print(mask,"invalid marked seed",w,flush=True)
        continue
    start=time.monotonic()
    T=valid_types(A,range(0,256,2))
    P=pair_rules(A,T)
    # Keep tables for a tracked real vertex of each type m. The fresh
    # robber types refine old ones by exactly one adjacency bit.
    cache={}
    for i,m in enumerate(T):
        H=add(A,m)
        S=[t|(e<<8) for j,t in enumerate(T) for e in range(2) if P[i][e]>>j&1]
        assert set(S)==set(valid_types(H,range(0,512,2)))
        cache[m]=(S,pair_rules(H,S))
    alive=set(T)
    print("seed",mask,"types",len(T),"preparation seconds",round(time.monotonic()-start,2),flush=True)
    while True:
        L=sorted(alive)
        base=abstraction(A,L,pair_rules(A,L))
        if not base[0]:
            print(mask,"CLOSED",base,flush=True)
            break
        rm=[]
        for m in L:
            S,K=cache[m]
            inds=[j for j,t in enumerate(S) if t%256 in alive]
            acts=[S[j] for j in inds]
            def select(x):
                return sum(1<<i for i,j in enumerate(inds) if x>>j&1)
            sub=[(0,select(K[j][1])) for j in inds]
            ok,_,_=abstraction(add(A,m),acts,sub)
            if not ok: rm.append(m)
        print(mask,"base rounds",base[2],"excluded",rm,flush=True)
        if not rm:
            print(mask,"remaining types",L,flush=True)
            break
        alive.difference_update(rm)
```
