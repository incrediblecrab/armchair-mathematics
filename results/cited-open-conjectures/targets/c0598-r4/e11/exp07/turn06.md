```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

P=[p for p in product(range(3),repeat=4) if next((a for a in p if a),0)==1]
def f(p,q):
    return (p[0]*q[1]-p[1]*q[0]+p[2]*q[3]-p[3]*q[2])%3
A=[sum(1<<j for j in range(80) if i//2!=j//2 and
       (bool(f(P[i//2],P[j//2])) ^ ((i^j)&1))) for i in range(80)]
B=[a|1<<j for j,a in enumerate(A)]
roots=[
(0,2,5,8,28,47),(0,2,5,8,28,49),(0,2,5,8,28,65),(0,2,5,8,28,67),
(0,2,5,8,32,57),(0,2,5,8,32,69),(0,2,5,8,32,75),(0,2,5,10,29,77),
(0,2,5,10,31,59),(0,2,5,14,33,77),(0,2,5,14,39,59),(0,2,8,10,26,38),
(0,2,8,11,26,39),(0,2,10,19,31,59),(0,2,10,25,29,79),(0,2,10,29,37,77)]

def has_path(S):
    def ext(u,Z,k):
        nxt=A[u]&Z
        if k==5: return bool(nxt)
        return any(ext(j,Z&~A[u]&~(1<<j),k+1) for j in bits(nxt))
    return any(ext(i,S^(1<<i),1) for i in bits(S))

def components(S):
    while S:
        K=T=S&-S
        while T:
            b=T&-T; T-=b
            z=A[b.bit_length()-1]&S&~K; K|=z; T|=z
        yield K
        S^=K

def cliques(E,R,P,X):
    if not P:
        if not X: yield R
        return
    u=max(bits(P|X),key=lambda j:(E[j]&P).bit_count())
    for j in bits(P&~E[u]):
        b=1<<j
        yield from cliques(E,R|b,P&E[j],X&E[j])
        P^=b; X|=b

@lru_cache(maxsize=180000)
def chordal(S):
    if S.bit_count()<=3: return True
    for v in bits(S):
        Z=S&A[v]
        if all(not Z&~B[u] for u in bits(Z)):
            return chordal(S^(1<<v))
    return False

@lru_cache(maxsize=90000)
def peel(S):
    if chordal(S): return True
    cc=list(components(S))
    if len(cc)>1: return all(peel(C) for C in cc)
    return any(chordal(S&~B[u]) and peel(S^(1<<u)) for u in bits(S))

def reduce_root(F,U):
    pairs=[B[i]|B[j] for i,j in combinations(bits(F),2)]
    while True:
        U=next(C for C in components(U) if C&F)
        assert not F&~U
        W=U
        for j in bits(U):
            if any(not (U&~B[j]&~p) for p in pairs):
                if F>>j&1: return 0
                W^=1<<j
        if W==U: return U
        U=W

def kind(q,U):
    if any(chordal(U&~B[i]) for i in q): return "one fixed guard + chordal"
    if any(chordal(U&~B[i]&~B[j]) for i,j in combinations(q,2)):
        return "two fixed guards + chordal"
    D=[list(components(U&~B[i])) for i in q]
    if any(all(any(chordal(C&~B[j]) for j in q) for C in d) for d in D):
        return "second cycle guard depends on component"
    if any(all(peel(C) or any(chordal(C&~B[j]) for j in q) for C in d) for d in D):
        return "conditional retained/omitted guard"
    return "unclassified"

hist=Counter()
for q in roots:
    F=sum(1<<i for i in q)
    opt=sum(1<<j for j in range(80) if not F&(3<<(j&~1)) and not has_path(F|1<<j))
    E=[0]*80
    for i,j in combinations(bits(opt),2):
        if i//2!=j//2 and not has_path(F|1<<i|1<<j):
            E[i]|=1<<j; E[j]|=1<<i
    for O in cliques(E,0,opt,0):
        U=reduce_root(F,F|O)
        hist[kind(q,U) if U else "domination/connectivity"]+=1
print("Envelope certificates, first applicable type:",dict(hist),flush=True)

def game(A,k):
    n=len(A); full=(1<<n)-1; nb=[m|1<<i for i,m in enumerate(A)]
    bb=np.array(nb,dtype=np.uint64)
    w=np.full((n,)*k,full,dtype=np.uint64)
    for ax in range(k):
        dims=[1]*k; dims[ax]=n
        w&=~bb.reshape(dims)
    ix=tuple(zip(*combinations_with_replacement(range(n),k)))
    tabs=[]
    for start in range(0,n,8):
        tab=[0]*256
        for m in range(1,256):
            j=start+(m&-m).bit_length()-1
            tab[m]=tab[m&(m-1)]|(nb[j] if j<n else 0)
        tabs.append(np.array(tab,dtype=np.uint64))
    history=[]
    while True:
        rows=w[ix].tolist()
        history.append((sum(x.bit_count() for x in rows),sum(x!=0 for x in rows)))
        e=np.zeros_like(w)
        for i,tab in enumerate(tabs): e|=tab[((w>>(8*i))&255).astype(np.intp)]
        for ax in range(k):
            z=e.swapaxes(0,ax)
            e=np.stack([np.bitwise_and.reduce(z[list(bits(m))],axis=0) for m in nb]).swapaxes(0,ax)
        new=w&e
        if np.array_equal(new,w): return history
        w=new

examples=[
[0,2,8,10,12,15,16,29,37,53,77],
[0,2,8,11,14,26,36,39,54,59,60,66,72,79],
[0,2,8,10,26,28,30,38,55,71]]
for ids in examples:
    S=sum(1<<i for i in ids)
    assert len(list(components(S)))==1
    n=len(ids); a=[sum(1<<j for j,u in enumerate(ids) if A[v]>>u&1) for v in ids]
    def path_subset(C):
        degrees=sorted((a[i]&C).bit_count() for i in bits(C))
        if degrees!=[1,1,2,2,2,2]: return False
        reach=todo=C&-C
        while todo:
            b=todo&-todo; todo-=b
            z=a[b.bit_length()-1]&C&~reach; todo|=z; reach|=z
        return reach==C
    subsets=list(combinations(range(n),6))
    count=sum(path_subset(sum(1<<i for i in t)) for t in subsets)
    def dominates(T):
        rem=S
        for i in T: rem&=~B[i]
        return not rem
    dom=next(T for k in range(1,n+1) for T in combinations(ids,k) if dominates(T))
    print("IDs",ids,"edges",sum(m.bit_count() for m in a)//2,"P6",count,"of",len(subsets),
          "minimum dominating set",dom,"W1,W2,W3",[game(a,k) for k in (1,2,3)],flush=True)
```
