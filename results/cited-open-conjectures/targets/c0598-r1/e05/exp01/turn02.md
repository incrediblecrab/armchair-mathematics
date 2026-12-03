```python
from itertools import product
from random import Random
from time import monotonic
from collections import Counter

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

# b=0, then h disjoint K(q,q)'s, then independent exits adjacent to b.
# Exit entry 0 skips a component; 1+s*(q+1)+j covers side s and,
# if j<q, vertex j of the other side. Its nonneighbors in a component
# it meets are independent, preventing a b-rooted induced P5.
def graph(q,h,rows):
    n = 1+2*q*h+len(rows)
    A = [0]*n
    def edge(u,v):
        A[u] |= 1<<v
        A[v] |= 1<<u
    for i,a,d in product(range(h),range(q),range(q)):
        edge(1+2*q*i+a,1+2*q*i+q+d)
    for k,row in enumerate(rows,1+2*q*h):
        edge(0,k)
        for i,t in enumerate(row):
            if t:
                s,j = divmod(t-1,q+1)
                start = 1+2*q*i
                for a in range(q):
                    edge(k,start+s*q+a)
                if j<q:
                    edge(k,start+(1-s)*q+j)
    return A

def rootpath(A):
    def dfs(path,allowed):
        if len(path)==5:
            return path
        u = path[-1]
        for v in bits(A[u]&allowed):
            ans = dfs(path+(v,),allowed & ~(A[u]|(1<<u)))
            if ans:
                return ans
    return dfs((0,), (1<<len(A))-2)

def fixed(A):
    n = len(A)
    U = (1<<n)-1
    B = [a|(1<<i) for i,a in enumerate(A)]
    L = [tuple(bits(m)) for m in B]
    pairs = [(i,j) for i in range(n) for j in range(i,n)]
    S = [[U & ~(a|b) for b in B] for a in B]
    rounds = [sum(S[i][j].bit_count() for i,j in pairs)]
    while True:
        bad = [[0]*n for _ in A]
        cache = {0:U}
        for i,j in pairs:
            s = S[i][j]
            if s not in cache:
                reach = 0
                for v in bits(s):
                    reach |= B[v]
                    if reach==U: break
                cache[s] = U ^ reach
            bad[i][j] = bad[j][i] = cache[s]
        # OR over both independent cop steps, including passes; symmetric
        # input lets the same one-coordinate update be used twice.
        mid = [[0]*n for _ in A]
        for i in range(n):
            for j in range(n):
                b = 0
                for d in L[j]:
                    b |= bad[i][d]
                mid[j][i] = b
        changed = 0
        for i,j in pairs:
            b = 0
            for d in L[i]:
                b |= mid[j][d]
            old = S[i][j]
            S[j][i] = S[i][j] = old & ~b
            changed += (old & b).bit_count()
        if not changed:
            return S,rounds
        rounds.append(rounds[-1]-changed)

def witnesses(A,S):
    ans = {}
    for c in bits(A[0]):
        for z in bits(A[c] & ~A[0] & ~1):
            for r in bits(A[z] & S[0][c]):
                for xb in bits(A[r] & A[0] & S[c][z]):
                    for xc in bits(A[r] & A[c] & S[0][z]):
                        p = (0,c,z,r,xb,xc)
                        if len(set(p)) < 6: continue
                        e = A[xb]>>xc & 1
                        target = {(0,1),(1,2),(2,3),(3,4),(3,5),(0,4),(1,5)}
                        if e: target.add((4,5))
                        if all(bool(A[p[i]]>>p[j]&1)==((i,j) in target)
                               for i in range(6) for j in range(i+1,6)):
                            ans.setdefault(e,p)
                            if len(ans)==2: return ans
    return ans

rng = Random(260319)
def trials():
    for q in (2,3,4,5):
        h = 1
        types = range(1,2*(q+1)+1)
        for pure in (False,True):
            rows = [(t,) for t in types if pure or (t-1)%(q+1)!=q]
            yield q,h,rows,'single'
    for q,h in ((2,2),(3,2),(3,3),(4,2),(3,4),(4,3)):
        for mode in ('aligned','mixed','sparse','sparse','mixed'):
            for rep in range(3):
                rows = []
                for i,s,j in product(range(h),range(2),range(q)):
                    t = 1+s*(q+1)+j
                    row = []
                    for l in range(h):
                        if l==i: row.append(t)
                        elif mode=='sparse' and rng.randrange(2): row.append(0)
                        elif mode=='aligned': row.append(1+s*(q+1)+rng.randrange(q))
                        else: row.append(1+rng.randrange(2)*(q+1)+rng.randrange(q))
                    rows.append(tuple(row))
                yield q,h,sorted(set(rows)),mode

start = monotonic()
found = {}
stats = Counter()
longest = {}
for q,h,rows,mode in trials():
    if monotonic()-start>175: break
    A = graph(q,h,rows)
    assert rootpath(A) is None
    S,rounds = fixed(A)
    surv = rounds[-1]
    stats[q,h, bool(surv)] += 1
    key = (q,h)
    if key not in longest or len(rounds)>len(longest[key]):
        longest[key] = rounds
    if surv:
        w = witnesses(A,S)
        for e,p in w.items():
            if e not in found:
                found[e] = p
                print('ROOTED WITNESS',e,'q,h,mode,rows',q,h,mode,rows,
                      'seed',p,'order',len(A),'rounds',rounds,flush=True)
        if len(found)==2: break
print('stats',dict(stats),'longest trajectories',longest,flush=True)
```
