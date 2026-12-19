```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def build(s, t, mode):
    # Q consists of the edges of two label cliques on disjoint supports.
    # Two Q vertices are adjacent exactly when their label edges are disjoint.
    # Each side of D has a star for every label but the last in its support.
    banks = [range(s), range(s,s+t)]
    pairs = [p for bank in banks for p in combinations(bank,2)]
    q = len(pairs)
    labels = [i for bank in banks for i in list(bank)[:-1]]
    A = list(range(q,q+s-1))
    B = list(range(q+s-1,q+s+t-2))
    g = [0]*(q+len(labels))
    def add(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for i,j in combinations(range(q),2):
        if not set(pairs[i]).intersection(pairs[j]):
            add(i,j)
    for i,p in enumerate(pairs):
        for d,l in enumerate(labels,q):
            if l in p:
                add(i,d)
    for a in A:
        for b in B:
            add(a,b)
    for side in (A,B):
        for i,j in combinations(range(len(side)),2):
            if (mode == "clique" or
                mode == "minus_one" and (i,j)!=(0,1) or
                mode == "minus_path" and j-i!=1):
                add(side[i],side[j])
    assert all(any(g[x]>>d&1 for d in A+B) for x in range(q))
    assert all(any((g[x] & sum(1<<v for v in A+B)) == 1<<d
                   for x in range(q)) for d in A+B)
    return g,A,B,(1<<q)-1,(1<<len(list(combinations(banks[0],2))))-1

def path_count(g,k):
    def dfs(v,avail,left):
        nxt = avail & g[v]
        if left==1:
            return nxt.bit_count()
        return sum(dfs(w,avail & ~g[v],left-1) for w in bits(nxt))
    full = (1<<len(g))-1
    return sum(dfs(v,full ^ (1<<v),k-1) for v in range(len(g)))//2

def holes(g,mask):
    c = Counter()
    # Enumerate induced paths with their first vertex minimum; close them
    # only when the last vertex is the second neighbour of the first.
    for u in bits(mask):
        higher = mask & ~((1<<(u+1))-1)
        for v in bits(higher & g[u]):
            def ext(x,avail,length):
                nxt = avail & g[x]
                if length >= 3:
                    c[length+1] += (nxt & g[u]).bit_count()
                if length < 5:
                    for w in bits(nxt & ~g[u]):
                        ext(w,avail & ~g[x],length+1)
            ext(v,higher ^ (1<<v),2)
    assert all(v%2==0 for v in c.values())
    return tuple(c[k]//2 for k in (4,5,6))

def fixed(g,A=None,B=None,region=None,k=3):
    n = len(g)
    full = (1<<n)-1
    assert n<=63
    if region is None:
        region=full
    closed=[u | 1<<i for i,u in enumerate(g)]
    H=np.array(closed,dtype=np.uint64)
    moves=[list(bits(u)) for u in closed]
    shape=(n,)*k
    def along(a,i):
        return a.reshape((1,)*i+(n,)+(1,)*(k-i-1))
    safe=np.full(shape,np.uint64(region))
    for i in range(k):
        safe &= ~along(H,i)
    legal=np.ones(shape,dtype=bool)
    if A is not None:
        for side in (A,B):
            flags=np.array([v in side for v in range(n)])
            contains=np.zeros(shape,dtype=bool)
            for i in range(k):
                contains |= along(flags,i)
            legal &= contains
    X=np.where(legal,safe,np.uint64(0))
    reps=tuple(np.array([c for c in combinations_with_replacement(range(n),k)
                         if legal[c]],dtype=np.intp).T)
    hist=[]
    while True:
        m=X[reps]
        sizes=[int(x).bit_count() for x in m]
        hist.append((sum(sizes),int(np.count_nonzero(m)),min(sizes)))
        R=np.zeros_like(X)
        for i,cl in enumerate(H):
            R |= np.where(X & cl,np.uint64(1<<i),np.uint64(0))
        R[~legal]=np.uint64(full)
        for ax in range(k):
            old=R.swapaxes(0,ax)
            new=np.empty_like(old)
            for i,ix in enumerate(moves):
                new[i]=np.bitwise_and.reduce(old[ix],axis=0)
            R=new.swapaxes(0,ax)
        Y=X & R
        if np.array_equal(X,Y):
            return len(sizes),hist
        X=Y

for s,t in ((4,4),(5,5),(5,6),(6,6),(6,7)):
    for mode in (("clique","minus_one","minus_path","independent") if (s,t)==(6,6)
                 else ("clique",)):
        g,A,B,Q,bank=build(s,t,mode)
        p6=path_count(g,6)
        print("sizes,D internal edges,n,P6",s,t,mode,len(g),p6,flush=True)
        if p6:
            continue
        missed=Q & ~(g[A[0]]|g[B[0]])
        nopen,hist=fixed(g,A,B,region=Q)
        print("missed holes C4,C5,C6 at representative guard pair",holes(g,missed),
              "restricted openings/history(states,covered,min replies at opening)",
              nopen,hist,flush=True)
        if hist[-1][1]==nopen:
            print("unrestricted",fixed(g),"P5",path_count(g,5),flush=True)
            if (s,t)==(6,6):
                print("restrict robber to first bank",fixed(g,A,B,region=bank),
                      "unrestricted two cops",fixed(g,k=2),flush=True)
```
