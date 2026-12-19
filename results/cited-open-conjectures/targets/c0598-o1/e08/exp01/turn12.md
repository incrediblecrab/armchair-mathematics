```python
from itertools import combinations as cb, combinations_with_replacement as cr, product
from functools import reduce
from operator import or_
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def mask(z): return sum(1<<i for i in z)
def union(z): return reduce(or_,z,0)

def test(N):
    # Coarsen a nonseed trace a second time to its set of adjacent seed
    # vertices. Allow even signatures not realizable by any three labels.
    # A win in this relaxation applies to EVERY triple representation of S.
    n=len(N); V=(1<<n)-1
    H=[set() for _ in range(6)]; H[0].add((0,0,0)); counts=[0]*6
    def dfs(i,v,p,h,d):
        if d==6: raise ValueError("P6 seed")
        counts[d-1]+=1; H[d].add((v,h,v|p|N[i]))
        for j in bits(N[i]&~(v|p)): dfs(j,v|1<<j,p|N[i],h,d+1)
    for i in range(n): dfs(i,1<<i,0,1<<i,1)
    def patt(T):
        near=[mask(j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
        allT=(1<<len(T))-1; cache={}
        def f(A,x):
            if (A,x) not in cache:
                v=allT
                for i in bits(A): v&=near[i] if x>>i&1 else ~near[i]
                cache[A,x]=v
            return cache[A,x]
        return f
    raw=list(range(1<<n)); f=patt(raw); bad=0
    for a in range(3):
        for A,x,h in H[a]:
            for B,y,_ in H[5-a]:
                if not h&B: bad|=f(A|B,x|y)
    T=[t for j,t in enumerate(raw) if not bad>>j&1]
    f=patt(T); allT=(1<<len(T))-1
    extmove=[allT]*len(T); ban={}
    for a in range(3):
        for A,x,h in H[a]:
            for B,y,_ in H[4-a]:
                if h&B: continue
                p,q=f(A|B,x),f(A|B,y)
                if p and q: ban[p]=ban.get(p,0)|q; ban[q]=ban.get(q,0)|p
    for p,q in ban.items():
        for j in bits(p): extmove[j]&=~q
    # For paths between distinct external positions with the same signature,
    # passing is already sufficient at this resolution.
    moves=[(N[i]|(1<<i))|(f(1<<i,1<<i)<<n) for i in range(n)]
    moves += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,extmove))]
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=3)]).reshape(n,n,n)
    tri=tuple(np.array(z) for z in zip(*C))
    nb=[list(bits(v|1<<i)) for i,v in enumerate(N)]
    order=np.array(sum(nb,[])); off=np.cumsum([0]+[len(q) for q in nb[:-1]])
    allpos=(1<<(n+len(T)))-1
    F=[allpos&~(moves[i]|moves[j]|moves[k]) for i,j,k in C]
    hist=[]
    while True:
        hist.append((sum(x.bit_count() for x in F),sum(bool(x) for x in F)))
        cache={x:union(moves[i] for i in bits(x)) for x in set(F)}
        X=np.array([cache[x] for x in F],dtype=object)[cube]
        for a in range(3): X=np.bitwise_and.reduceat(X.take(order,axis=a),off,axis=a)
        G=[v&w for v,w in zip(F,X[tri].tolist())]
        if G==F: break
        F=G
    return len(T),hist,counts

def adj(S):return [mask(j for j,t in enumerate(S) if not t&s) for s in S]
petersen=[mask(c) for c in cb(range(5),2)]
for name,S in [('Petersen',petersen),('Petersen minus v',petersen[1:]),
               ('ten-label survivor one twin per pair',petersen),
               ('C6',[11,84,161,262,56,448]),
               ('triangle-only witness 13',[1153,146,1092,392,336,2192,1552,224,2240,2432,3200,1792,14336]),
               ('triangle-only witness 12',[1153,146,1092,1048,592,3088,224,3136,896,3200,1792,14336])]:
    print(name,test(adj(S)),flush=True)

# Search all connected induced subgraphs of Petersen up to S5, looking for
# a smaller seed that already excludes every completion in the relaxation.
from itertools import permutations
perms=[[petersen.index(mask(p[a] for a in bits(s))) for s in petersen] for p in permutations(range(5))]
seen=set(); stats=Counter()
for n in range(5,10):
    for c in cb(range(10),n):
        k=min(tuple(sorted(p[j] for j in c)) for p in perms)
        if k in seen: continue
        seen.add(k); N=adj([petersen[i] for i in k]); r=1
        while (v:=r|union(N[i] for i in bits(r)))!=r:r=v
        if r.bit_count()!=n: continue
        q,h,_=test(N); win=h[-1][1]<len(list(cr(range(n),3)))
        stats[n,win]+=1
        if win:print("uniformly excluding induced seed (Petersen index tuple,signatures,hist)",k,q,h,flush=True)
print("connected Petersen subseed orbits (order,excludes)",sorted(stats.items()),flush=True)
```
