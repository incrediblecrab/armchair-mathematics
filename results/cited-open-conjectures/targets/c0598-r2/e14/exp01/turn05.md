```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import networkx as nx

def bits(s):
    while s:
        b=s & -s
        yield b.bit_length()-1
        s-=b

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def root_half(K,F):
    A=K[:]+[0]*(1+len(F))
    for j,t in enumerate(F,8):
        edge(A,7,j)
        for i in bits(t): edge(A,i,j)
    return A

def p6(A):
    def dfs(x,free,k):
        m=A[x]&free
        if k==2: return bool(m)
        return any(dfs(y,free & ~A[x] & ~(1<<y),k-1) for y in bits(m))
    return any(dfs(x,((1<<len(A))-1)^(1<<x),6) for x in range(len(A)))

def resists(A,Q):
    # Robber confined to Q; both mobile cops may start anywhere.
    n=len(A)
    N=[t|1<<i for i,t in enumerate(A)]
    nb=[list(bits(t)) for t in N]
    W=[[Q & ~(x|y) for y in N] for x in N]
    dilation=[0]*(Q+1)
    for s in range(1,Q+1):
        dilation[s]=dilation[s&(s-1)] | (Q&N[(s&-s).bit_length()-1])
    while True:
        if any(0 in row for row in W): return False
        reach=[[dilation[s] for s in row] for row in W]
        tmp=[[Q]*n for _ in N]
        for x,ns in enumerate(nb):
            for u in ns:
                for y,a in enumerate(reach[u]):
                    tmp[x][y]&=a
        changed=False
        for x in range(n):
            for y in range(x+1):
                m=W[x][y]
                for v in nb[y]: m&=tmp[x][v]
                if not m: return False
                changed |= (m!=W[x][y])
                W[x][y]=W[y][x]=m
        if not changed: return True

for idx,F in [(268,(73,82,100)),(448,(18,36,73)),(577,(18,36,73))]:
    G=nx.graph_atlas(idx)
    K=[sum(1<<j for j in G[i]) for i in range(7)]
    H=root_half(K,F)
    assert not p6(H) and resists(H,2047)
    rows=[]
    tally=Counter()
    for u in range(127):
        for v in range(8):
            t=u|(v<<8)
            A=H[:]+[0,0]
            edge(A,11,12) # z=11, g=12, h=7
            for i in bits(t): edge(A,11,i)
            if max(map(int.bit_count,A))>7: continue
            tally['degree']+=1
            if p6(A): continue
            tally['path']+=1
            # Empty core petals deleted from H fold onto h in H.
            # The robber cannot leave H past fixed g. Track its projection.
            # If capture of the projection occurs at h, keep that cop at h
            # while the other approaches the actual robber.
            if not resists(A,2047): continue
            tally['evasion']+=1
            rows.append((u,v))
    print("core",idx,K,"row counts",dict(tally),"surviving (core,3-petal masks)",rows,flush=True)
    # Rows with u=0 are deleted when reducing the opposite half; how many
    # nonempty-core rows can coexist subject only to core and active-petal caps?
    cap=[7-x.bit_count() for x in H]
    R=[u|(v<<8) for u,v in rows if u]
    counts=[0]*8
    exact3=0
    syms=[p for p in permutations(range(7))
          if all(sum(1<<p[j] for j in bits(K[i]))==K[p[i]] for i in range(7))]
    allowed={tuple(sorted(sum(1<<p[j] for j in bits(t)) for t in F)) for p in syms}
    def pack(start,chosen):
        global exact3
        k=len(chosen)
        counts[k]+=1
        if k==3 and tuple(sorted(t&127 for t in chosen)) in allowed: exact3+=1
        if k==7:return
        for i in range(start,len(R)):
            t=R[i]
            if any(cap[j]==0 for j in bits(t)): continue
            for j in bits(t):cap[j]-=1
            pack(i,chosen+[t])
            for j in bits(t):cap[j]+=1
    pack(0,[])
    print("nonempty-row multisets by size",counts,"at size 3 fitting a resistant opposite half",exact3,flush=True)
```
