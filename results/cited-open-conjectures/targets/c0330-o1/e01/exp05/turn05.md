```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

# Close the coverage gap: turn 2 listed layouts only through eight petals.
# Work with every allowed petal multiplicity, not a larger fixed search box.
pairs = list(combinations(range(4), 2))
perms = list(permutations(range(4)))
def image(f, p):
    return sum(((f >> pairs.index(tuple(sorted((p[i], p[j]))))) & 1) << k
               for k, (i,j) in enumerate(pairs))
Fs = [f for f in range(64) if all(image(f,p) >= f for p in perms)]
members = [[i for i in range(4) if T >> i & 1] for T in range(16)]
types = [t for a in range(1,5) for t in combinations_with_replacement(range(16),a)]
a = np.array([len(t) for t in types], dtype=np.int32)
V = np.array([[sum(1 << j for j,b in enumerate(t) if b & T == T)
               for t in types] for T in range(16)], dtype=np.uint8)
pc = np.array([t.bit_count() for t in range(16)], dtype=np.int32)
Z = pc[V]
cost = 6*(a*(a-1)//2 + sum(Z[1<<i] for i in range(4))) - 5*a
big = 100000
cache = {}
def layouts(R):
    if R not in cache:
        ls = [t for r in range(1,R+1)
              for t in combinations_with_replacement(range(1,5),r)]
        cache[R] = ls, np.array([[t.count(j) for j in range(1,5)] for t in ls],
                                dtype=np.int32)
    return cache[R]

covered = {(1,), (2,), (3,), (4,), (1,1), (1,2), (1,3), (1,4), (2,2), (2,3),
           (1,1,1), (1,1,2), (1,1,3), (1,1,1,1), (1,1,1,2)}
for r in range(5,22):
    covered.update([(1,)*r, (1,)*(r-1)+(2,)])
surv = set()
profiles = Counter()
maxR = maxL = 0

for f in Fs:
    adj = [0]*4
    for k,(i,j) in enumerate(pairs):
        if f>>k&1:
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    autos = [p for p in perms if image(f,p)==f]
    Ts = {U:[T for T in range(16) if not T&U and all(
             (T|U)&~(adj[i]|1<<i)==0 for i in members[T])] for U in range(1,16)}
    for d in product(*(range(5+j.bit_count()) for j in adj)):
        L = sum(d)
        if L<4 or any(tuple(d[i] for i in p)<d for p in autos):
            continue
        profiles['examined'] += 1
        # The core has no universal vertex after reduction, so the total
        # overcount among its four missing-neighbor sets is exactly L-s.
        sl = max(4,max(d))
        loss = [max([0,sum(d[i] for i in members[W])-(L-sl)]
                    + [d[i] for i in members[W]]) for W in range(16)]
        ok = np.ones(len(types),bool)
        req = []
        for i in range(4):
            if not d[i]:
                continue
            U = 1<<i
            cover = V[U].copy()
            possible = np.zeros(len(types),bool)
            for T in Ts[U]:
                good = Z[T|U]+T.bit_count() >= loss[T|U]
                possible |= good
                cover |= V[T]*good
            ok &= cover==V[0]
            req.append(possible)
        if not ok.any():
            continue
        for k,(i,j) in enumerate(pairs):
            if f>>k&1:
                continue
            U = 1<<i|1<<j
            good = np.zeros(len(types),bool)
            for T in Ts[U]:
                good |= Z[T|U]+T.bit_count() >= loss[T|U]
            req.append(good)
        def mins(arr,mask):
            return np.array([arr[mask & (a==j)].min(initial=big)
                             for j in range(1,5)],dtype=np.int32)
        c = mins(cost,ok)
        low = int(c.min())
        assert low>0
        w = [mins(cost,ok & t) for t in req]
        peak = int(max([low]+[v.min() for v in w]))
        budget = 15+6*(L-f.bit_count())
        if peak>budget:
            continue
        R = 1+(budget-peak)//low
        maxR,maxL = max(maxR,R),max(maxL,L)
        ls,ct = layouts(R)
        base = ct@c
        keep = base<=budget
        for v in w:
            keep &= np.any((ct>0) & (base[:,None]+v-c<=budget),axis=1)
        if not keep.any():
            continue

        # A singleton with its sole X-neighbor x missing at least two
        # cores cannot occur twice. After adding the edge between copies,
        # both have degree s+2 and must be path vertices. The only possible
        # s-center is the core, in whose neighborhood the edge is isolated.
        bounded = sorted(int(cost[k]) for k in range(16) if ok[k] and
                         k.bit_count()==1 and d[members[k][0]]>=2)
        unlimited = [int(cost[k]) for k in range(16) if ok[k] and
                     not (k.bit_count()==1 and d[members[k][0]]>=2)]
        one = sorted(bounded + [min(unlimited,default=big)]*R)
        pref = np.array([0]+list(np.cumsum(one[:R])),dtype=np.int32)
        keep &= base-ct[:,0]*c[0]+pref[ct[:,0]]<=budget
        # Degree lower bounds, applied both individually and jointly.
        demands = [max(0,d[i]+1-adj[i].bit_count()) for i in range(4)]
        for U in range(1,16):
            need = sum(demands[i] for i in members[U])
            if not need or not keep.any():
                continue
            wt = sum(Z[1<<i] for i in members[U])
            for lam in (2,4,6,9,12):
                red = mins(cost-lam*wt,ok)
                keep &= ct@red+lam*need<=budget
        if keep.any():
            profiles['surviving']+=1
            surv.update(ls[k] for k in np.flatnonzero(keep))

print("profiles",dict(profiles),"initial finite bounds (petals,reduced s)",(maxR,maxL))
print("all surviving layouts by petal count",sorted(Counter(map(len,surv)).items()))
print("surviving layouts",sorted(surv,key=lambda t:(len(t),t)))
print("not decided in turns 3-4",sorted(surv-covered))
assert not (surv-covered)

# Give a directly reproducible failed candidate illustrating why the
# common-clique screen is not itself a saturation test.
def omega_table(nb):
    w=[0]*(1<<len(nb))
    for M in range(1,len(w)):
        bit=M&-M
        w[M]=max(w[M-bit],1+w[(M-bit)&nb[bit.bit_length()-1]])
    return w

def center(nb):
    w=omega_table(nb)
    best=-1
    def dfs(v,P,common):
        nonlocal best
        if w[common]<=best:
            return
        if P.bit_count()==5:
            best=w[common]
            return
        nxt=nb[v]&~P
        while nxt:
            b=nxt&-nxt
            nxt-=b
            u=b.bit_length()-1
            dfs(u,P|b,common&nb[u])
    for i in range(len(nb)):
        dfs(i,1<<i,nb[i])
    return best

def example():
    s=4
    # Q=K5 comprises the core and its singleton petal.
    for f in Fs:
        for rows in combinations_with_replacement(range(15),5):
            if rows.count(0)>1:
                continue
            e=30+f.bit_count()-sum(r.bit_count() for r in rows)
            if e>=30:
                continue
            nb=[0]*9
            def flip(i,j):
                nb[i]^=1<<j
                nb[j]^=1<<i
            for k,(i,j) in enumerate(pairs):
                if f>>k&1: flip(i,j)
            for j,R in enumerate(rows,4):
                for i in range(j):
                    if i>=4 or not R>>i&1: flip(i,j)
            if min(t.bit_count() for t in nb)<5:
                continue
            missing=[(i,j) for i,j in combinations(range(9),2) if not nb[i]>>j&1]
            if any((nb[i]&nb[j]).bit_count()<4 for i,j in missing):
                continue
            w=omega_table(nb)
            if any(w[nb[i]&nb[j]]<4 for i,j in missing):
                continue
            before=center(nb)
            if before>=s:
                continue
            after={}
            for i,j in missing:
                flip(i,j)
                after[i,j]=center(nb)
                flip(i,j)
            if min(after.values())<s:
                print("failed example: X-edge mask, Q missing-X masks, edges, RHS,"
                      " base max center, every addition's max center:",
                      f,rows,e,30,before,after)
                return
example()
```
