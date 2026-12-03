```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def edge(x,y): return (min(x,y),max(x,y))
def move(F,u,t):
    return frozenset(edge((u*x+t)%16,(u*y+t)%16) for x,y in F)
def step(x): return min(x%16,(-x)%16)

def signed(rows):
    maps, basis, n = [], {}, 0
    for row in rows:
        adj = [[] for _ in range(16)]
        for x,y in row:
            adj[x].append(y)
            adj[y].append(x)
        assert all(len(a)==2 for a in adj)
        bits,seen = {},set()
        for x in range(16):
            if x in seen: continue
            n+=1
            prev,cur=x,min(adj[x])
            while True:
                seen.add(prev)
                bits[edge(prev,cur)]=(1<<n)|int(prev>cur)
                if cur==x: break
                a,b=adj[cur]
                prev,cur=cur,(a if b==prev else b)
        for old in maps:
            common=bits.keys() & old.keys()
            assert len(common)==2
            e=1
            for k in common: e ^= bits[k]^old[k]
            while e>1 and e.bit_length() in basis:
                e ^= basis[e.bit_length()]
            if e==1: return False
            if e: basis[e.bit_length()]=e
        maps.append(bits)
    return True

D=frozenset({(0,8),(4,12)})
opts=[[] for _ in range(8)]
for d in range(1,8):
    for i in range(8):
        x,y=edge(i,(i+d)%8)
        opts[x].append((y,d,i))
target=[1,2,2,2,1,2,2,2]
deg=[0]*8
pick=[]
marked=set()
reps=[]
def visit():
    masks=[0]*8
    for _,d,i in pick: masks[d]|=1<<i
    if sorted(m.bit_count() for m in masks[1:]) != [0,0,0,1,2,2,2]: return
    for j in (1,2,3,4):
        if sum((a&((a<<j)|(a>>(8-j)))).bit_count() for a in masks)!=(j!=4): return
    f=next(d for d in range(1,8) if masks[d].bit_count()==1)
    F=D|frozenset(edge((i+t)%16,(i+d+t)%16) for _,d,i in pick for t in (0,8))
    if (F,f) in marked: return
    equiv={(move(F,u,t),step(u*f)) for u in range(1,16,2) for t in (0,4)}
    marked.update(equiv)
    fixed=frozenset(edge(i,(i+f)%16) for i in range(16))
    if signed([fixed]+[move(F,1,t) for t in range(8)]):
        reps.append((f,tuple(masks[1:])))
def dfs(x):
    if x==8:
        visit()
        return
    k=target[x]-deg[x]
    avail=[a for a in opts[x] if deg[a[0]]<target[a[0]]]
    for C in combinations(avail,k):
        for y,_,_ in C: deg[y]+=1
        if all(deg[y]<=target[y] for y,_,_ in C):
            pick.extend(C)
            dfs(x+1)
            if k: del pick[-k:]
        for y,_,_ in C: deg[y]-=1
dfs(0)
assert len(reps)==8
print("Signable (fixed step, seven 8-bit masks), normalized representatives:",sorted(reps))

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def triples(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n+1-x)]
def enumerate_profiles(f,masks,parity):
    H=[d for d,m in enumerate(masks,1) if m.bit_count()==2]
    Z=[d for d,m in enumerate(masks,1) if not m]
    V,T={},{}
    for r in (0,2):
        vs=[]
        for h,z in product(triples(7-r),triples(7)):
            a=[0]*7
            a[f-1]=2
            for d,c in zip(H+Z,h+z): a[d-1]=c
            a=tuple(a)
            if dot(a,a)+2*r*r!=46: continue
            if parity and sum(a[::2])%2: continue
            vs.append(a)
        V[r]=sorted(vs)
        lookup={a:i for i,a in enumerate(V[r])}
        # In a same-r triple, subtract the mean within H and within Z
        # from each row. The three resulting vectors have diagonal 28/3
        # and off-diagonal -14/3, hence sum to zero.
        sums=tuple(6 if d==f else 7-r if d in H else 7 for d in range(1,8))
        ts=[]
        for i,j in combinations(range(len(vs)),2):
            a,b=V[r][i],V[r][j]
            if dot(a,b)+2*r*r!=32: continue
            c=tuple(s-x-y for s,x,y in zip(sums,a,b))
            k=lookup.get(c,-1)
            if k>j:
                assert dot(a,c)==dot(b,c)==dot(a,b)
                ts.append((i,j,k))
        T[r]=ts
    A=np.array(V[0],dtype=np.int32).reshape(-1,7)
    B=np.array(V[2],dtype=np.int32).reshape(-1,7)
    C=(A@B.T==32)
    U=np.array(T[2],dtype=np.intp).reshape(-1,3)
    used=[set(),set()]
    n=0
    example=None
    for t in T[0]:
        cand=C[list(t)].all(axis=0)
        matches=U[cand[U].all(axis=1)]
        if len(matches):
            n+=len(matches)
            used[0].update(t)
            used[1].update(matches.ravel().tolist())
            if example is None:
                example=([V[0][i] for i in t],[V[2][i] for i in matches[0]])
    return tuple(len(V[r]) for r in (0,2)),tuple(len(T[r]) for r in (0,2)),n,tuple(map(len,used)),example

f,m=sorted(reps)[0]
print("Before even-cut parity: (individuals r=0,2; triples; sextuples; used profiles)",
      enumerate_profiles(f,m,False)[:4])
for f,m in sorted(reps):
    result=enumerate_profiles(f,m,True)
    print("After even-cut parity",f,m,result[:4])
    if result[4] and (f,m)==sorted(reps)[0]: print("Example count sextuple:",result[4])
```
