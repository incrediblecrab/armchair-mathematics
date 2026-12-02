```python
from itertools import combinations
from collections import Counter
from math import gcd
import time

cases = {
    8: [(0,1,2,3,4,5,6)],
    9: [(0,1,2,3,4,5,6),(0,1,2,3,4,6,7)],
    10: [(0,1,2,3,4,5,6),(0,1,2,3,4,5,7),(0,1,2,3,5,6,7)],
    11: [(0,1,2,3,4,5,6)],
    12: [(0,1,2,3,6,7,8),(0,1,2,4,5,8,9),(0,1,3,4,6,7,9)],
    14: [(0,1,2,3,7,8,9)],
    15: [(0,1,2,5,6,10,11)],
    16: [(0,1,2,3,8,9,10),(0,1,4,5,8,9,12)],
    18: [(0,1,2,3,9,10,11),(0,1,2,6,7,12,13)],
    20: [(0,1,2,3,10,11,12)],
    21: [(0,1,2,7,8,14,15)]
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def sub(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask

def solve(Q,W,n):
    Q = sorted(Q,key=lambda x:(x.bit_count(),x))
    k = len(Q)
    full = (1<<k)-1
    conflict,down,up = [],[],[]
    for x in Q:
        conflict.append(sum(1<<j for j,y in enumerate(Q) if not W[x]&W[y]))
        down.append(sum(1<<j for j,y in enumerate(Q) if (x&y)==y))
        up.append(sum(1<<j for j,y in enumerate(Q) if (x&y)==x))
    def greedy(P):
        A = 0
        while P:
            i = min(bits(P),key=lambda j:(conflict[j]&P).bit_count())
            A |= 1<<i
            P &= ~(conflict[i]|(1<<i))
        return A
    bestset = greedy(full)
    nodes = 0
    def search(P,A):
        nonlocal bestset,nodes
        nodes += 1
        best = bestset.bit_count()
        if A.bit_count()+P.bit_count() <= best:
            return
        free = sum(1<<i for i in bits(P) if not P&conflict[i])
        A |= free
        P ^= free
        if not P:
            if A.bit_count()>best:
                bestset=A
            return
        # A partition into conflict cliques bounds the additional score.
        budget=best-A.bit_count()
        R=P
        groups=0
        while R:
            j=min(bits(R),key=lambda i:(conflict[i]&R).bit_count())
            R ^= 1<<j
            cand=R&conflict[j]
            while cand:
                v=min(bits(cand),key=lambda i:((R&conflict[i]).bit_count(),
                                                -(cand&conflict[i]).bit_count()))
                R ^= 1<<v
                cand &= conflict[v]
            groups+=1
            if groups+R.bit_count()<=budget:
                return
            if groups>budget:
                break
        # There is a maximum family closed under subsets. Including j
        # forces its subsets; excluding j excludes all supersets.
        j=max(bits(P),key=lambda i:((P&conflict[i]).bit_count()*(P&up[i]).bit_count(),
                                    (P&down[i]).bit_count()))
        inc=down[j]&P
        search(P&~(inc|conflict[j]),A|inc)
        search(P&~up[j],A)
    search(full,0)
    winning=[Q[i] for i in bits(bestset)]
    assert all(W[x]&W[y] for x in winning for y in winning)
    return winning,nodes

def test(n,D):
    start=time.monotonic()
    host=[sum(1<<((d+s)%n) for d in D) for s in range(n)]
    assert len(set(host))==n
    W={}
    for s,H in enumerate(host):
        for x in sub(H):
            W[x]=W.get(x,0)|(1<<s)
    elig={x:h for x,h in W.items() if h.bit_count()>=3}
    autos=[a for a in range(1,n) if gcd(n,a)==1 and
           sum(1<<((a*d)%n) for d in D) in host]
    def can(X):
        return min(tuple(sorted(a*(x-o)%n for x in X)) for a in autos for o in X)
    triples={can(X) for X in combinations(D,3)}
    hist=Counter()
    nodes=0
    for X in sorted(triples):
        x=sum(1<<i for i in X)
        if x not in elig:
            continue
        Q=[y for y,h in elig.items() if h&W[x]]
        if len(Q)<=128:
            continue
        winning,steps=solve(Q,W,n)
        hist[len(Q),len(winning)]+=1
        nodes+=steps
        if len(winning)>128:
            A={s for w in winning for s in sub(w)}
            M=sorted(w for w in A if not any(w!=v and (w&v)==w for v in A))
            table=[[next(i for i,H in enumerate(host) if ((u|v)&H)==(u|v))
                    for v in M] for u in M]
            print("COUNTEREXAMPLE:",n,D,"maximal omissions (bit masks)",M,
                  "shift matrix",table,"downward-closure count",len(A),flush=True)
            raise SystemExit
    print(n,D,"(pool,clique):anchor orbits",sorted(hist.items()),
          "nodes",nodes,"seconds",round(time.monotonic()-start,2),flush=True)
    return hist

total=Counter()
for n,Ds in cases.items():
    for D in Ds:
        total.update(test(n,D))
print("Combined histogram:",sorted(total.items()))
```
