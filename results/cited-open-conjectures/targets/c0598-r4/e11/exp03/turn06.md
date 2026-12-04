```python
from itertools import combinations_with_replacement, permutations
from functools import cache
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np

# Stronger necessary condition: guard every clique outside a chosen triangle
# of layers. If the triangle is two-cop win, this uses just m-1 cops.
# An empty layer pair also suffices: guard all other layers, then send the
# free cop to the robber's clique. A full pair is dominated by one cop.
def run(q):
    start = monotonic()
    F = (1 << q)-1
    R = [tuple(((a<<s) | (a>>(q-s))) & F for s in range(q)) for a in range(F+1)]
    neck = [min(row) for row in R]
    to_min = [tuple(s for s in range(q) if row[s]==min(row)) for row in R]
    U = [[sum(1 << (i*u % q) for i in range(q) if a>>i&1) for a in range(F+1)]
         for u in range(1,q) if gcd(u,q)==1]
    neg = U[-1]
    reps = [a for a in range(1,F) if neck[a]==a]
    def gauge(a,b,c):
        return neck[a],neck[b],min(R[c][(-i-j)%q] for i in to_min[a] for j in to_min[b])
    def orbit(t):
        # Reversing the cycle of layers reverses and negates its directed
        # edge masks. Global multiplication by -1 removes that negation.
        return {gauge(*p) for u in U for p in permutations(tuple(u[v] for v in t))}
    @cache
    def cover(a,b):
        return any(a|y==F for y in R[neg[b]])
    inds = [tuple(i for i in range(q) if a>>i&1) for a in range(F+1)]
    @cache
    def leftsets(mask):
        return [(inds[mask & ~R[mask][s]], inds[F & ~(mask|R[mask][s])])
                for s in range(1,q)]
    @cache
    def rightsets(mask):
        return [(R[mask][s] & ~mask, F & ~(mask|R[mask][s])) for s in range(1,q)]
    def path6(t):
        # A P6 in three cliques has layer order AABBCC, up to renaming.
        # Fix the middle two vertices at B0,Bs. Choose A1 adjacent only
        # to B0 and A0 adjacent to neither. Both C vertices must miss both A's.
        x,y,z=t
        for a,b,c in ((x,y,z),(y,z,x),(z,x,y)):
            across = R[neg[c]]
            for (A1,A0),(C0,C1) in zip(leftsets(neg[a]),rightsets(b)):
                if not A0 or not C0 or not C1:
                    continue
                for i in A1:
                    f=C0 & ~across[i]
                    g=C1 & ~across[i]
                    if f and g and any(f & ~across[j] and g & ~across[j] for j in A0):
                        return True
        return False

    def board(t):
        a,b,c=t
        H=((F,a,neg[c]),(neg[a],F,b),(c,neg[b],F))
        return [sum(R[H[i][j]][v] << (j*q) for j in range(3)) for i in range(3) for v in range(q)]
    def dfs6(N):
        def step(v,avail,left):
            opts=(N[v]^(1<<v)) & avail
            if left==1:
                return bool(opts)
            while opts:
                bit=opts & -opts
                opts^=bit
                if step(bit.bit_length()-1,avail & ~N[v],left-1):
                    return True
            return False
        return any(step(i*q,(1<<len(N))-1,5) for i in range(3))

    def game2(N):
        n=len(N)
        full=np.uint32((1<<n)-1)
        V=np.array(N,dtype=np.uint32)
        W=full & ~(V[:,None] | V[None,:])
        if not W.all():
            return "dominating pair"
        rows=[[v for v in range(n) if h>>v&1] for h in N]
        width=max(map(len,rows))
        adj=np.array([r+[r[0]]*(width-len(r)) for r in rows],dtype=np.intp)
        tabs=[]
        for s in range(0,n,8):
            size=1<<min(8,n-s)
            tab=[0]*size
            for i in range(1,size):
                bit=i & -i
                tab[i]=tab[i^bit] | N[s+bit.bit_length()-1]
            tabs.append(np.array(tab,dtype=np.uint32))
        while True:
            reach=np.zeros_like(W)
            for i,tab in enumerate(tabs):
                reach |= tab[(W>>(8*i)) & (len(tab)-1)]
            # bad[D] = robber positions from which no legal reply reaches W(D).
            bad=full ^ reach
            pre=np.bitwise_or.reduce(bad[adj],axis=1)
            pre=np.bitwise_or.reduce(pre.T[adj],axis=1).T
            nxt=W & ~pre
            if not nxt.all():
                return "two cops win after moving"
            if np.array_equal(nxt,W):
                return "three cops needed"
            W=nxt

    seen=set()
    stats=Counter()
    triples=[]
    for a,b,c in combinations_with_replacement(reps,3):
        if cover(a,b) or cover(b,c) or cover(c,a):
            continue
        for z in set(R[c]):
            key=gauge(a,b,z)
            if key in seen:
                continue
            o=orbit(key)
            assert key in o
            seen.update(o)
            t=min(o)
            stats["no rainbow pair"]+=1
            p=path6(t)
            if stats["no rainbow pair"]%101==1:
                assert p==dfs6(board(t))
            if p:
                continue
            stats["P6-free"]+=1
            res=game2(board(t))
            stats[res]+=1
            if res=="three cops needed":
                triples.append(t)
    print("q",q,"all connected nonempty/proper triangle-mask orbits after filter:",
          dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    print("P6-free c=3 triangle representatives:",sorted(triples)[:100],
          "of",len(triples),flush=True)

for q in range(5,10):
    run(q)
```
