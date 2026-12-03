```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import ITotalizer

start = monotonic()
E = list(combinations(range(7), 2))
idx = {e:i for i,e in enumerate(E)}
V = list(product(range(3), repeat=3))
add = [[V.index(tuple((x+y)%3 for x,y in zip(a,b))) for b in V] for a in V]
opp = [V.index(tuple(-x%3 for x in a)) for a in V]

# Enumerate the full ternary kernel on K7, not just kernels on induced K6s.
free = [i for i,(a,b) in enumerate(E) if b!=6 and (a,b)!=(0,1)]
M = 3**len(free)
ids = np.empty(M, dtype=np.int16)
packs = np.empty(M, dtype=np.uint64)
lut = np.array([0,1,3], dtype=np.uint64)
for st in range(0,M,32768):
    en = min(M,st+32768)
    t = np.arange(st,en,dtype=np.int32)
    x = np.zeros((len(t),21),dtype=np.int8)
    for i in free:
        x[:,i] = t%3
        t //= 3
    x[:,0] = (-x.sum(1))%3
    d = np.zeros((len(t),7),dtype=np.int8)
    for i,(a,b) in enumerate(E):
        if b!=6:
            d[:,a] += x[:,i]
            d[:,b] += x[:,i]
    for a in range(6):
        n = (-d[:,a])%3
        x[:,idx[a,6]] = n
        d[:,a] += n
        d[:,6] += n
    assert not np.any(d%3)
    k = 12-x.sum(1)//3
    h = (-(d[:,:3]//3))%3
    ids[st:en] = 27*k+9*h[:,0]+3*h[:,1]+h[:,2]
    packed = np.zeros(en-st,dtype=np.uint64)
    for i in reversed(range(21)):
        packed = (packed<<2)|lut[x[:,i]]
    packs[st:en] = packed
order = np.argsort(ids,kind='stable')
bounds = np.searchsorted(ids[order],np.arange(352))
pool = packs[order]
seeds = {s:pool[bounds[s]:bounds[s+1]] for s in range(351) if bounds[s]<bounds[s+1]}
del order,ids,packs
print("K7 kernel size",M,"signatures of usable lengths",len(seeds),flush=True)

def coeff(n,cap):
    a = [1]
    for _ in range(n):
        a = [sum(a[max(0,j-cap):j+1]) for j in range(len(a)+cap)]
    return a

ways4, ways21 = coeff(4,2), coeff(21,2)
whole = [V.index(tuple(int(i!=j) for j in range(3))) for i in range(3)]
single = [V.index(tuple(int(i==j) for j in range(3))) for i in range(3)]
def sigmask(p):
    dp = [1]+[0]*26  # dp[h] is a bitset of attainable whole-triple counts.
    for i,(u,c) in enumerate(p):
        for v,n in ((whole[i],u),(single[i],c)):
            src = add[opp[v]]
            for _ in range(n):
                dp = [a|((dp[j]<<1)&8191) for a,j in zip(dp,src)]
    return sum(1<<s for s in seeds if dp[s%27] & (1<<(s//27)))

# Any 15 residual edges contain a nonempty degree-zero subsequence mod 3:
# apply D(C3^7)=15 to their endpoint-incidence vectors. Branch over EVERY
# signature that can occur within those 15 edges (including length 15).
steps = [(12-s//27,s%27) for s in seeds if 1<=12-s//27<=5]
def forced(mask,r):
    @lru_cache(None)
    def rec(z,h):
        if z>12:
            return False
        if (mask>>(27*(12-z)+h))&1:
            return True
        return r-3*z>=15 and all(rec(z+j,add[h][v]) for j,v in steps)
    return rec(0,0)

stats, cls = Counter(), Counter()
def record(tag,w):
    stats[tag] += w
    cls[tag] += 1

pending = []
for p in combinations_with_replacement(product(range(3),range(9)),3):
    r = 66-3*sum(u+c for u,c in p)
    if not 0<=r<=42:
        continue
    w = (6//prod(factorial(n) for n in Counter(p).values())
         *prod(ways4[c] for u,c in p)*ways21[r])
    mask = sigmask(p)
    if mask>>(27*12)&1:
        record('whole triples',w)
    elif forced(mask,r):
        record('15-edge recursion',w)
    else:
        pending.append((r,mask,p,w))
total = sum(stats.values())+sum(x[3] for x in pending)
assert total==sum(a*b for i,a in enumerate(coeff(15,8))
                  for j,b in enumerate(coeff(6,2)) if i+j==66)
print("before SAT",dict(cls),"remaining",len(pending),"total",total,
      "seconds",round(monotonic()-start,1),flush=True)

# Search for a residual vector avoiding every liftable seed. Imposing
# weight >= r is equivalent to weight r by downward closure of avoidance.
S = Solver(name='g4')
for i in range(21):
    S.add_clause([-(2*i+2),2*i+1])
sel = {s:43+i for i,s in enumerate(seeds)}
tot = ITotalizer(lits=list(range(-42,0)),ubound=41,top_id=max(sel.values()))
for cl in tot.cnf.clauses:
    S.add_clause(cl)
top = tot.top_id
# Lex leader under the four interchangeable low vertices. At length 36
# their four degrees must all be multiples of three, including at vertex 6.
for perm in permutations(range(3,7)):
    v = (0,1,2)+perm
    pairs = []
    for e,(a,b) in enumerate(E):
        f = idx[tuple(sorted((v[a],v[b])))]
        if e!=f:
            pairs.extend([(2*e+1,2*f+1),(2*e+2,2*f+2)])
    eq = None
    for a,b in pairs:
        pre = [] if eq is None else [-eq]
        S.add_clause(pre+[-a,b])
        top += 1
        S.add_clause(pre+[a,b,top])
        S.add_clause(pre+[-a,-b,top])
        eq = top

known = set()
evenbits = sum(1<<(2*i) for i in range(21))
def block(s,x):
    x = int(x)
    if x in known:
        return
    known.add(x)
    hi = x & (evenbits<<1)
    bits = hi | ((x&evenbits)&~(hi>>1))
    cl = [-sel[s]]
    while bits:
        b = bits&-bits
        cl.append(-b.bit_length())
        bits ^= b
    S.add_clause(cl)

for s,arr in seeds.items():
    if s==324:
        continue
    stride = 1 if s//27>=9 else max(1,len(arr)//64)
    for x in arr[::stride]:
        block(s,x)

# Exact indexed count for a concrete miss of the restricted test. This
# final check allows factors that break triples, so a filter miss alone
# is never reported as a counterexample.
def indexed_check(p,rv):
    T = [0]*21
    for i,(u,c) in enumerate(p):
        T[idx[tuple(j for j in range(3) if j!=i)]] = u
        for j in range(3,7):
            q = min(2,c)
            T[idx[i,j]] = q
            c -= q
    m = tuple(3*t+a for t,a in zip(T,rv))
    assert sum(m)==66 and all(a<=(8 if i<3 else 2) for (i,j),a in zip(E,m))
    assert comb(66,33)<2**63
    dp = np.zeros((37,9,9,9,3,3,3),dtype=np.int64)
    dp[(0,)*7] = 1
    n = 0
    for (a,b),c in zip(E,m):
        axes = tuple(i+1 for i in (a,b) if i<6)
        for _ in range(c):
            n += 1
            k = min(n,36)
            dp[1:k+1] += np.roll(dp[:k],(1,)*len(axes),axis=axes)
    assert int(dp[36].sum())==comb(66,36)
    return m,int(dp[(36,0,0,0,0,0,0)])

cores = []
concretes = []
queries = 0
def check(row,budget,rounds):
    global queries
    r,mask,p,w = row
    if any(rr<=r and sub&mask==sub for rr,sub in cores):
        return 'SAT exclusion'
    ss = [s for s in reversed(sorted(seeds)) if mask>>s&1]
    length_lit = -tot.rhs[42-r]
    ass = [length_lit]+[sel[s] for s in ss]
    for _ in range(rounds):
        if monotonic()-start>241:
            return None
        S.conf_budget(budget)
        queries += 1
        ans = S.solve_limited(assumptions=ass)
        if ans is None:
            return None
        if ans is False:
            core = set(S.get_core() or [])
            cores.append((r if length_lit in core else 0,
                          sum(1<<s for s in ss if sel[s] in core)))
            return 'SAT exclusion'
        model = set(S.get_model())
        rv = [int(2*i+1 in model)+int(2*i+2 in model) for i in range(21)]
        ex = sum(rv)-r
        assert ex>=0
        for i,v in enumerate(rv):
            cut = min(v,ex)
            rv[i] -= cut
            ex -= cut
        packed = sum(((1<<n)-1)<<(2*i) for i,n in enumerate(rv))
        avoid = np.uint64(((1<<42)-1)^packed)
        count = 0
        for s in ss:
            arr = seeds[s]
            hit = arr[(arr&avoid)==0]
            if len(hit):
                for x in hit[::max(1,len(hit)//24)][:32]:
                    block(s,x)
                count += len(hit)
                if count>=160:
                    break
        if not count:
            if len(concretes)<12:
                m,N = indexed_check(p,rv)
                concretes.append((m,N))
                if N==0:
                    print("COUNTEREXAMPLE G=C9^3+C3^3 lex K7 edges",m,
                          "length",sum(m),"N36",N,flush=True)
                    raise SystemExit
            return 'restricted-test miss (class weight)'
    return None

for budget,rounds in ((2200,5),(10000,25),(35000,120)):
    nxt = []
    for row in sorted(pending,key=lambda x:(x[0],x[1].bit_count(),x[2])):
        tag = check(row,budget,rounds)
        if tag is None:
            nxt.append(row)
        else:
            record(tag,row[3])
    pending = nxt
    print("budget",budget,"remaining classes",len(nxt),"class counts",dict(cls),
          "elapsed",round(monotonic()-start,1),flush=True)
    if not pending or monotonic()-start>241:
        break
for r,mask,p,w in pending:
    record('unresolved (class weight)',w)
assert sum(stats.values())==total
print("K7 final labelled totals",dict(stats),"of",total)
print("SAT queries",queries,"cores",len(cores),"seed clauses",len(known))
print("concrete restricted misses: exact (lex table,N36)",concretes[:4])
S.delete()
tot.delete()
```
