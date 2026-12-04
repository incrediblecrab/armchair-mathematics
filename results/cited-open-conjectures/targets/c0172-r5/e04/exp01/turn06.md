```python
from collections import defaultdict
from itertools import combinations, permutations, product

# Check the articulation step needed to pass from the tested triangle blocks
# to the entire peeled graph. Normalize the articulation's color to zero.
# A bridge is colored properly; a degree-two block contribution is any pair.
perms = [(0,) + p for p in permutations((1,2,3))]
def orbit(S):
    return {frozenset(p[c] for c in S) for p in perms}
small = [frozenset([c]) for c in (1,2,3)] + [
    frozenset(p) for p in combinations(range(4),2)]
for n in (2,3):
    checked = 0
    for parts in product(small, repeat=n):
        possible = {parts[0]}  # The entire parent block's coloring stays fixed.
        for S in parts[1:]:
            possible = {U|V for U in possible for V in orbit(S)}
        assert max(map(len,possible)) >= min(3,sum(map(len,parts)))
        checked += 1
    print("ALL LOCAL MERGES PASSED",n,checked,flush=True)

# Independently count *all* admissible dual trees, including nonminimal
# trees. Count target/tree incidences, not isomorphism classes.
words = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
]
def dual(w):
    inc = defaultdict(list)
    for i in range(3):
        j = (i+1)%3
        M = [0,1+i,4+i,7+4*i,4+j,1+j,8+4*i,9+4*i,10+4*i]
        for k,t in enumerate(w.split()):
            for u,v in combinations([M[int(c)] for c in t],2):
                inc[tuple(sorted((u,v)))].append(10*i+k)
    return {e:tuple(d) if len(d)==2 else (d[0],30) for e,d in inc.items()}

def rotate(v):
    if v==0: return 0
    if v<=3: return 1+v%3
    if v<=6: return 4+(v-3)%3
    return 7+(v-7+4)%12

def targets(D,m):
    for v in range(19):
        U = sorted(a^b^v for a,b in D if v in (a,b))
        for K in combinations(U,3):
            if len(set(K)&{1,2,3})<m: continue
            o=[(v,K)]
            for _ in range(2):
                t,L=o[-1]
                o.append((rotate(t),tuple(sorted(map(rotate,L)))))
            if o[0]==min(o):
                yield v,K,len(set(o))

def tree_hist(D,t,K):
    edges=[]
    for (a,b),(u,v) in D.items():
        required=t in (a,b)
        if required and a^b^t in K: continue
        edges.append((min(u,v),max(u,v),required))
    edges.sort()
    last={v:k for k,(a,b,_) in enumerate(edges) for v in (a,b)}
    # State: partition of used frontier vertices into forest components.
    # Bit 30 (the root) is never forgotten. A closed nonroot component is
    # rejected, even when it closes at the very last edge.
    root=1<<30
    dp={(root,):1}
    shift=50  # coefficients <= 2^48, so packed integer addition has no carry
    for k,(u,v,req) in enumerate(edges):
        a,b=1<<u,1<<v
        forget=(a if u!=30 and last[u]==k else 0)|(b if v!=30 and last[v]==k else 0)
        nxt=defaultdict(int)
        for P,w in dp.items():
            if not req:
                Q=tuple(sorted(c&~forget for c in P))
                if not Q or Q[0]!=0: nxt[Q]+=w
            ca=next((c for c in P if c&a),0)
            cb=next((c for c in P if c&b),0)
            if ca and ca==cb: continue
            merged=(ca|cb|a|b)&~forget
            if not merged: continue
            Q=tuple(sorted([c for c in P if c not in (ca,cb)]+[merged]))
            nxt[Q]+=w<<shift
        dp=nxt
    assert set(dp)=={(root,)}
    z=dp[(root,)]
    return {k:(z>>(k*shift))% (1<<shift) for k in range(49)
            if (z>>(k*shift))% (1<<shift)}

grand=0
for h,(w,needed,copies) in enumerate(zip(words,(3,2),(2,6)),1):
    D=dual(w)
    assert len(D)==48
    total=defaultdict(int)
    for t,K,mult in targets(D,needed):
        H=tree_hist(D,t,K)
        print("EXACT ORBIT",h,t,K,"mult",mult,"trees",sum(H.values()),
              "shortest",min(H),H[min(H)],"longest",max(H),flush=True)
        for k,n in H.items(): total[k]+=mult*n
    print("CLASS REPRESENTATIVE",h,"full target/tree incidences",sum(total.values()),
          "by deletion size",dict(sorted(total.items())),flush=True)
    grand+=copies*sum(total.values())
print("ALL EIGHT DISKS, target/tree incidences",grand)
```
