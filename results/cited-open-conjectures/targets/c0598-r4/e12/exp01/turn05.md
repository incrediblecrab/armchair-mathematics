```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import reduce
from operator import or_, and_
from collections import Counter

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def union(it): return reduce(or_,it,0)
def graph(edges,n):
    A=[0]*n
    for i,j in edges: A[i]|=1<<j; A[j]|=1<<i
    return tuple(A)
def add(A,z):
    return tuple(a|(((z>>i)&1)<<len(A)) for i,a in enumerate(A))+(z,)
def p6(A):
    def dfs(u,avail,left):
        if not left: return True
        return any(dfs(i,avail&~(A[u]|1<<i),left-1) for i in bits(A[u]&avail))
    return any(dfs(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))
def relays(A,p,q,sz):
    # v,x,y,r,p,q = 0,...,5. Types: (adjacency to named, component H?).
    n=len(A)
    Z=[z for z in range(1<<n) if not p6(add(A,z))]
    pair={}
    for i,z in enumerate(Z):
        for w in Z[i:]:
            b=sum(1<<e for e in range(2) if not p6(add(add(A,z),w|(e<<n))))
            pair[z,w]=pair[w,z]=b
    T=[(z,h) for z in Z for h in (0,1)
       if (not h or not z&1) and (h or z&1 or not z&56)]
    ext=[[],[]]
    for i,(z,h) in enumerate(T,n):
        if h and z&6 in (2,4): ext[int(bool(z&4))].append(i)
    branches=[]
    for I,J in product(cwr(ext[0],sz[0]-1),cwr(ext[1],sz[1]-1)):
        V=I+J
        if all(pair[T[i-n][0],T[j-n][0]] for i,j in cb(V,2)):
            branches.append(V)
    B=(1<<len(branches))-1
    support=[B]*(n+len(T))
    for k in ext[0]+ext[1]: support[k]=0
    for b,V in enumerate(branches):
        for k in set(V): support[k]|=1<<b
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,n+len(T))]
    for i,(z,h) in enumerate(T,n):
        for j in bits(z): N[i].add(j); N[j].add(i)
        for j,(w,g) in enumerate(T,n):
            if (pair[z,w]&2 and (h==g or (w|z)&1)):
                N[i].add(j)
    rows=list(cwr(range(n),3)); ix={c:j for j,c in enumerate(rows)}
    idx=lambda c:ix[tuple(sorted(c))]
    moves=[{idx(d) for d in product(*(bits(A[j]|1<<j) for j in c))} for c in rows]
    W=[[0 if any(i in N[j] for j in c) else v for i,v in enumerate(support)] for c in rows]
    # Original row plus both relay directions, simultaneously against this type support.
    R=idx((0,1,2))
    def joint():
        ans=W[R][3]
        for a,b,k in ((1,2,p),(2,1,q)):
            C,D=idx((a,b,k)),idx((a,k,3))
            val=0
            for s in N[3]:
                if W[C][s]:
                    val|=W[C][s]&union(W[D][t] for t in N[s]&N[b])
            ans&=val
        return ans
    hist=[]
    while True:
        j=joint()
        hist.append((W[R][3].bit_count(),j.bit_count()))
        if not j: break
        pre=[[union(row[t] for t in ns) for ns in N] for row in W]
        W2=[[reduce(and_,(pre[d][i] for d in M),w) if w else 0
             for i,w in enumerate(row)] for row,M in zip(W,moves)]
        if W2==W: break
        W=W2
    print("pq",int(bool(A[p]>>q&1)),"split",sz,"types",len(T),"branches",len(branches),
          "history (original,joint witnesses)",hist,flush=True)
    if j:
        print("surviving branches by (number of distinct touching types on x,y, including p,q)",
              sorted(Counter(tuple(1+len({k for k in set(branches[b])&set(g) if T[k-n][0]&8})
                               for g in ext) for b in bits(j)).items()),flush=True)
for pq in (0,1):
    A=graph([(0,1),(0,2),(1,2),(1,4),(2,5),(3,4),(3,5)]+([(4,5)] if pq else []),6)
    for sz in ((5,2),(4,3)): relays(A,4,5,sz)
```
