```python
from functools import cache
from itertools import combinations
from collections import Counter
import heapq
import shutil
import importlib.util
import sympy as sp

@cache
def triangulations(lo, hi):
    if hi <= lo + 2:
        return ((),)
    return tuple(tuple(sorted(L + R + tuple(
        e for e in ((lo,k),(k,hi)) if e[1]-e[0] > 1)))
        for k in range(lo+1,hi)
        for L in triangulations(lo,k) for R in triangulations(k,hi))

def canonical(T, N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N)))
                            for a,b in T))
               for s in (-1,1) for k in range(N))

def seed_data(T, N):
    n = len(T)
    B = sp.zeros(n)
    branches = 0
    sides = set(T) | {(i,i+1) for i in range(N-1)} | {(0,N-1)}
    for a,b,c in combinations(range(N),3):
        F = ((a,b),(b,c),(a,c))
        if not set(F) <= sides:
            continue
        branches += int(set(F) <= set(T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j = T.index(x),T.index(y)
                B[i,j] += 1
                B[j,i] -= 1
    return B,branches

def crossed(x,y):
    a,b=x
    c,d=y
    return a<c<b<d or c<a<d<b

def segment_hosts(T, targets, B):
    n = len(T)
    adj = [sum(1<<j for j in range(n) if B[i,j]) for i in range(n)]
    connected = []
    for m in range(1,1<<n):
        seen = m & -m
        while True:
            new = seen
            for i in range(n):
                if seen>>i & 1:
                    new |= adj[i] & m
            if new == seen:
                break
            seen = new
        if seen == m:
            connected.append(m)
    H = {}
    for q,U in enumerate(targets):
        for x in U:
            path = sum(1<<i for i,y in enumerate(T) if crossed(x,y))
            for m in connected:
                if path & m == m:
                    H[m] = H.get(m,0) | 1<<q
    return H

# Dual Hilbert-basis completion. The prime product records the complete
# nonnegative vector: divisibility is componentwise domination. A last
# column is tagged by its direction; products of two tags are discarded.
def hilbert(T, targets, B):
    n=len(T)
    H=segment_hosts(T,targets,B)
    seg=sorted(H)
    signed=[(m,s) for m in seg for s in (1,-1)]
    V=[tuple(map(int,B.inv()[:,j])) for j in range(n)]
    cols=[tuple(s*(m>>i&1) for i in range(n)) for m,s in signed]
    cols += [tuple(-2*x for x in v) for v in V]
    primes=list(sp.primerange(2,500))[:len(cols)]
    allH=(1<<len(targets))-1
    G=[(1,int(primes[i]),-1 if i<len(signed) else i-len(signed),
        H[signed[i][0]] if i<len(signed) else allH,c)
       for i,c in enumerate(cols)]
    todo=set(range(n))
    sizes=[]
    while todo:
        def cost(i):
            p=sum(z[4][i]>0 for z in G)
            m=sum(z[4][i]<0 for z in G)
            return p*m,i
        r=min(todo,key=cost)
        todo.remove(r)
        heap=G[:]
        heapq.heapify(heap)
        seen={z[1] for z in G}
        kept={-1:[],0:[],1:[]}
        while heap:
            deg,h,tag,host,c=heapq.heappop(heap)
            val=c[r]
            s=(val>0)-(val<0)
            if any(h % z[1] == 0 for z in kept[0]):
                continue
            if s and any(abs(z[4][r])<=abs(val) and h%z[1]==0
                         for z in kept[s]):
                continue
            z=(deg,h,tag,host,c)
            kept[s].append(z)
            if s:
                for d2,h2,t2,H2,c2 in kept[-s]:
                    if (tag>=0 and t2>=0) or not (host&H2):
                        continue
                    key=h*h2
                    if key not in seen:
                        seen.add(key)
                        heapq.heappush(heap,(deg+d2,key,max(tag,t2),host&H2,
                                             tuple(a+b for a,b in zip(c,c2))))
        G=kept[0]
        sizes.append((r,len(G),len(seen)))
    ones=[[] for _ in range(n)]
    for deg,h,tag,host,c in G:
        if tag<0:
            continue
        segs=[]
        q=h//primes[len(signed)+tag]
        for i,col in enumerate(signed):
            while q%primes[i]==0:
                q//=primes[i]
                segs.append(col)
        assert q==1 and len(segs)==deg-1
        assert tuple(sum(s*(m>>i&1) for m,s in segs) for i in range(n)) == tuple(2*a for a in V[tag])
        base=2*deg+3
        pack=lambda v:sum(a*base**i for i,a in enumerate(v))
        sums={0}
        for m,s in segs:
            w=pack([s*(m>>i&1) for i in range(n)])
            sums |= {a+w for a in sums}
        split=pack(V[tag]) in sums
        ones[tag].append((split,host,tuple(segs)))
    return V,ones,sizes

for n in (4,6):
    N=n+3
    targets=triangulations(0,N-1)
    reps=sorted({canonical(T,N) for T in targets})
    branch=[T for T in reps if seed_data(T,N)[1]]
    print("A",n,"targets",len(targets),"seed orbits",len(reps),
          "branching orbits",len(branch),flush=True)
    if n==6:
        print("branching reps",branch)
        continue
    for T in branch:
        B,_=seed_data(T,N)
        V,ones,sizes=hilbert(T,targets,B)
        print("seed",T,"B",B.tolist(),"completion (row,zero,pending+processed)",sizes)
        for j,sol in enumerate(ones):
            bad=[(h,s) for ok,h,s in sol if not ok]
            unproved=0
            for h,_ in bad:
                unproved |= h
            print("direction",T[j],"v",V[j],"minimal union",len(sol),
                  "nonsplit union",len(bad),"all-power targets",
                  len(targets)-unproved.bit_count(),"of",len(targets),
                  "nonsplit sizes",dict(sorted(Counter(len(s) for _,s in bad).items())))
            if bad:
                h,s=min(bad,key=lambda a:(len(a[1]),a[1]))
                U=targets[(h&-h).bit_length()-1]
                print(" shortest: target",U,"signed segments",
                      [(sign,[T[i] for i in range(n) if m>>i&1]) for m,sign in s])
print("available HB accelerators",
      {x:shutil.which(x) for x in ("normaliz","4ti2-zsolve","zsolve","4ti2-graver")},
      "PyNormaliz",bool(importlib.util.find_spec("PyNormaliz")))
```
