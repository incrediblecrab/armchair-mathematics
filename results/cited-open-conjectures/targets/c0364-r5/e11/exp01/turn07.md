```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from time import monotonic

# Find every minimal dimension-two slice needed after the dimension-three
# obstructions. Include two *different* cyclic components, not just the
# one-component cases. Compute F(2) on their actual conjugated boundaries.
catalog = """
00000.10000.10000 10000.00000.10000 00000.11000.11000 10000.10000.11000
11000.00000.11000 00000.11100.11100 10000.11000.11100 11000.10000.11100
11100.00000.11100 00000.11110.11110 10000.11100.11110 11000.11000.11110
11000.11000.21100 11100.10000.11110 11110.00000.11110 00000.11111.11111
10000.11110.11111 11000.11100.11111 11000.11100.21110 11100.11000.11111
11100.11000.21110 11110.10000.11111 11111.00000.11111 11000.11110.21111
11000.21100.22110 11100.11100.21111 11100.11100.22110 11110.11000.21111
21100.11000.22110 11000.21110.22111 11100.11110.22111 11100.21100.22111
11110.11100.22111 21100.11100.22111 21110.11000.22111 11000.22110.22211
11100.21110.22211 11110.11110.22211 21100.21100.22211 21110.11100.22211
22110.11000.22211 11100.22110.32211 22110.11100.32211 22110.22110.33222
"""
A = [tuple(map(int,s.replace(".",""))) for s in catalog.split()]
def dual(p):
    return tuple(p[0]-x for x in reversed(p))
def flags(p):
    return p[10],(p[:5],p[5:10],dual(p[10:]))
def euler(f,g):
    v,X = f
    w,Y = g
    return v*w+sum(x*(y-z) for a,b in zip(X,Y)
                   for x,y,z in zip(a,b,(w,)+b[:-1]))
F = list(map(flags,A))
E = [[int(i==j)-euler(f,g) for j,g in enumerate(F)] for i,f in enumerate(F)]
out = [sum(1<<j for j,x in enumerate(row) if x) for row in E]
inc = [sum(1<<j for j in range(len(A)) if E[j][i]) for i in range(len(A))]
def ids(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b
@cache
def reach1(S):
    z = 0
    for i in ids(S):
        z |= out[i]
    return z
def rank(S):
    V = list(ids(S))
    return 1-len(V)+sum(E[i][j] for i in V for j in V)
def ears(S):
    first = reach1(S) & ~S
    last = 0
    for i in ids(S):
        last |= inc[i]
    todo = [(j,1<<j,S|first) for j in ids(first)]
    while todo:
        j,P,blocked = todo.pop()
        if (1<<j)&last:
            yield P
        else:
            todo.extend((k,P|(1<<k),blocked|out[j]) for k in ids(out[j]&~blocked))

cycles = set()
for i in range(len(A)):
    for P in ears(1<<i):
        S = P|(1<<i)
        if all((out[j]&S).bit_count()==1 for j in ids(S)):
            cycles.add(S)
one = {S for S in cycles if rank(S)==1}
two = {S for S in cycles if rank(S)==2}
for S in one:
    for P in ears(S):
        H = S|P
        if rank(H)==2:
            two.add(H)
assert (len(one),len(two))==(436,4164)

@cache
def boundary(S):
    return tuple(map(sum,zip(*(A[i] for i in ids(S)))))
def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))
cores = defaultdict(set)
for S in one:
    p = boundary(S)
    cores["one_cycle"].add(p)
    cores["two_copies"].add(plus(p,p))
for S in two:
    cores["one_rank_two_component"].add(boundary(S))
pairs = 0
for S,H in combinations(sorted(one),2):
    if not S&H and not (reach1(S)&H and reach1(H)&S):
        pairs += 1
        cores["two_components"].add(plus(boundary(S),boundary(H)))
print("Two-component supports:",pairs,"distinct boundaries by type:",
      sorted((t,len(ps)) for t,ps in cores.items()),flush=True)

# Determinant twists, simultaneous duality, and permuting the three
# invariant factors all preserve the coefficient. At rank five these
# symmetries also commute with repeating every row M times in rank 5M.
def options(a,b,v):
    n = len(v)
    def norm(p):
        return tuple(x-p[-1] for x in p)
    T = (norm(a),norm(b),dual(v))
    for U in (T,tuple(map(dual,T))):
        for x,y,z in set(permutations(U)):
            w = dual(z)
            d,r = divmod(sum(x)+sum(y)-sum(w),n)
            assert not r and d>=0
            yield x,y,tuple(d+t for t in w)
def key(T):
    a,b,v = T
    return sum(b),sum(x>0 for x in b),sum(v),T
@cache
def canon(p):
    return min(options(p[:5],p[5:10],p[10:]),key=key)
def transpose(p):
    return tuple(sum(x>=i for x in p) for i in range(1,p[0]+1))
def pad(p,n):
    return p+(0,)*(n-len(p))

@cache
def lr(a,m,v):
    # Row counts from right-to-left ballot prefixes and horizontal-strip
    # interlacing, enumerated without a coefficient cap.
    n = len(v)
    w = tuple(t-s for t,s in zip(v,a))
    assert min(w)>=0 and sum(w)==sum(m)
    m = tuple(x for x in m if x)
    L = len(m)
    if not L:
        return 1
    future = [sum(w[j+1:]) for j in range(n)]
    @cache
    def rows(j,prev,cnt):
        if j==n:
            return int(cnt==m)
        k = min(j+1,L)
        ub = [min(m[r]-cnt[r], cnt[r-1]-cnt[r] if r else w[j])
              for r in range(k)]
        lo = [max(0,m[r]-cnt[r]-future[j]) for r in range(k)]
        if any(m[r]-cnt[r]>future[j] for r in range(k,L)):
            return 0
        if any(l>u for l,u in zip(lo,ub)) or not sum(lo)<=w[j]<=sum(ub):
            return 0
        bounds = ([a[j-1]-a[j]+sum(prev[:r]) for r in range(k)]
                  if j else [w[j]])
        x = [0]*L
        def alloc(r,left):
            if left>bounds[r]:
                return 0
            if r==0:
                if not lo[0]<=left<=ub[0]:
                    return 0
                x[0]=left
                return rows(j+1,tuple(x),tuple(t+z for t,z in zip(cnt,x)))
            total = 0
            for z in range(max(lo[r],left-sum(ub[:r])),
                           min(ub[r],left-sum(lo[:r]))+1):
                x[r]=z
                total += alloc(r-1,left-z)
            return total
        return alloc(k-1,w[j])
    ans = rows(0,(0,)*L,(0,)*L)
    rows.cache_clear()
    return ans

@cache
def stretch(T,M):
    R = tuple(tuple(x for x in p for _ in range(M)) for p in T)
    C = tuple(transpose(p) for p in R)
    n = max(map(len,C))
    candidates = list(options(*R))+list(options(*(pad(p,n) for p in C)))
    return lr(*min(candidates,key=key))

types = defaultdict(set)
for label,ps in cores.items():
    for p in ps:
        types[canon(p)].add(label)
print("Canonical boundaries:",len(types),flush=True)
start = monotonic()
result = {}
for i,T in enumerate(sorted(types,key=key),1):
    c = lr(*T)
    result[T] = (c,stretch(T,2) if c in (2,3) else None)
    if i%100==0:
        print("progress",i,"seconds",round(monotonic()-start,1),flush=True)
for label,ps in sorted(cores.items()):
    print(label,"(unit,double) histogram; double omitted if unit >3:",
          sorted(Counter(result[canon(p)] for p in ps).items()))
ps = sorted(set.union(*cores.values()))
digest = sha256()
for p in ps:
    c,f = result[canon(p)]
    digest.update((",".join(map(str,p))+f":{c}:{f}\n").encode())
print("Distinct core records",len(ps),"SHA-256",digest.hexdigest())
print("Unexpected base-three doubles:",
      [(p,result[canon(p)]) for p in ps
       if result[canon(p)][0]==3 and result[canon(p)][1] not in (5,6)][:10])
```
