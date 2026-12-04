```python
from collections import Counter
from functools import lru_cache
from time import monotonic

clock = monotonic()
raw = list(map(int, """
1180591620751771041792 1180591620717411303425 152296319076978464391168
152296319072580417880065 152296319072546058141825 19495109433473995213111296
19495109432911045259689985 19495109432906647213179009 19495109432906612853457025
2495375188076292139049287680 2495375188004234545011359745 2495375188003671595057938561
19496290024531762670993537 2495375188003667197011443841 2495375188003667162653802625
319408025254357014550079864832 319408025245133642513225089025 319408025245061584919187161217
2495376368595855262422663297 319408025245061021969233756289 2495376368595292312469258369
319408025245061017571189342337 319408025245061017537098039425 319408026425725263230636392577
2495527484323307125429239937 319408026425653205636598481025 2495527484323307091069517953
319408026425652642686647156865 2495527484322744141116096642 319408177541452715093642969217
319408177541452715059283247233 319408177541380657499605057665 319408177541380657465247416449
319408177541380657465245319298 319408177541380094515293995138 319427520354566553558484779137
319427520354566549160438284417 319427520354566549126080643201 319427520354494491566400356482
319427520354494491532042715266 319427520354493928582089294082 319427521535158174275896098945
319427521535086112249454018818 638816202786513737028519084290
""".split()))
P = [tuple((k >> (7*i)) & 127 for i in range(15)) for k in raw]
# Choose field width from a proven bound, rather than assuming seven
# bits suffice even when every atom is used twice.
W = max(1, max(2*sum(col) for col in zip(*P)).bit_length())
atoms = [sum(x << (W*i) for i,x in enumerate(p)) for p in P]
def parts(k):
    z = tuple((k >> (W*i)) & ((1<<W)-1) for i in range(15))
    return z[:5],z[5:10],z[10:]
def dual(p):
    return tuple(p[0]-x for x in reversed(p))
def flag(k):
    a,b,v = parts(k)
    return v[0],(a,b,dual(v))
def euler(f,g):
    p,A = f
    q,B = g
    return p*q+sum(x*(y-z) for a,b in zip(A,B)
                   for x,y,z in zip(a,b,(q,)+b[:-1]))
N = len(atoms)
F = list(map(flag,atoms))
E = [[int(i==j)-euler(f,g) for j,g in enumerate(F)] for i,f in enumerate(F)]
out = [sum(1<<j for j,x in enumerate(row) if x) for row in E]
two = [sum(1<<j for j,x in enumerate(row) if x==2) for row in E]
inc = [sum(1<<i for i in range(N) if E[i][j]) for j in range(N)]
assert Counter(x for row in E for x in row if x)=={1:750,2:59}
assert all(not E[i][i] for i in range(N))

def ids(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S ^= b
@lru_cache(None)
def rank(S):
    return 1-S.bit_count()+sum((out[i]&S).bit_count()+(two[i]&S).bit_count()
                               for i in ids(S))
def ears(S):
    first = last = 0
    for i in ids(S):
        first |= out[i]
        last |= inc[i]
    first &= ~S
    def walk(v,P,forbidden):
        if (1<<v)&last:
            yield P
        else:
            for w in ids(out[v] & ~forbidden):
                yield from walk(w,P|(1<<w),forbidden|out[v])
    for v in ids(first):
        yield from walk(v,1<<v,S|first)

cycles = set()
for i in range(N):
    root = 1<<i
    def walk(v,S):
        if out[v]&root:
            cycles.add(S)
            return
        for w in ids(out[v] & ~(S | (root-1))):
            if not (inc[w] & (S ^ (1<<v)) or out[w] & (S ^ root)):
                walk(w,S|(1<<w))
    walk(i,root)
assert len(cycles)==493
low = {S for S in cycles if rank(S)<=2}
high = cycles-low
todo = list(low)
while todo:
    S = todo.pop()
    for P0 in ears(S):
        H = S|P0
        if rank(H)>=3:
            high.add(H)
        elif H not in low:
            low.add(H)
            todo.append(H)
print("Strong low supports by (size,rank):",
      sorted(Counter((s.bit_count(),rank(s)) for s in low).items()),flush=True)
print("High frontier by size:",sorted(Counter(s.bit_count() for s in high).items()),flush=True)

# A proper qualifying subset is itself on, or contains a member of,
# the high frontier. Enumerate submasks; no quadratic mask-list search.
def minimal_high(S):
    H = (S-1)&S
    while H:
        if H in high:
            return False
        H = (H-1)&S
    return True
minimal = [S for S in high if minimal_high(S)]
print("Minimal high supports by (size,rank):",
      sorted(Counter((s.bit_count(),rank(s)) for s in minimal).items()),flush=True)

def boundary(S):
    return sum(atoms[i] for i in ids(S))
tests = {}
def test(k,typ,S,D=0):
    tests.setdefault(k,{}).setdefault(typ,(S,D))
for S in low:
    test(boundary(S),"rank"+str(rank(S)),S)
    if rank(S)!=2:
        continue
    V = list(ids(S))
    fork, = [i for i in V if sum(E[i][j] for j in V)==2]
    join, = [j for j in V if sum(E[i][j] for i in V)==2]
    v = join
    D = 1<<v
    while v!=fork:
        v, = ids(out[v]&S)
        assert not D&(1<<v)
        D |= 1<<v
    test(boundary(S)+boundary(D),"doubled_shared",S,D)
for S in minimal:
    test(boundary(S),"high",S)
print("Distinct boundaries",len(tests),"by test category",
      sorted(Counter(t for ts in tests.values() for t in ts).items()),flush=True)

# Only for the UNIT coefficient, normalize determinant shifts in GL5,
# permute three SL5 factors, and simultaneously dualize them.
def norm(p):
    return tuple(x-p[-1] for x in p)
def canonical(a,b,v):
    T = (norm(a),norm(b),dual(v))
    candidates = []
    for U in (T,tuple(map(dual,T))):
        x,y,z = sorted(U,key=lambda p:(sum(p),p))
        t,r = divmod(sum(x)+sum(y)-sum(dual(z)),5)
        assert r==0 and t>=0
        candidates.append((y,x,tuple(t+w for w in dual(z))))
    return min(candidates,key=lambda T:(sum(T[1]),sum(T[2]),T))

@lru_cache(None)
def lr(a,m,v):
    cap = 4
    width = [v[j]-a[j] for j in range(5)]
    assert min(width)>=0 and sum(width)==sum(m)
    future = [sum(width[j+1:]) for j in range(5)]
    count = 0
    def row(j,prev,cnt):
        nonlocal count
        if j==5:
            assert cnt==m
            count+=1
            return
        ub = [min(m[r]-cnt[r], cnt[r-1]-cnt[r] if r else width[j])
              for r in range(j+1)]
        lo = [max(0,m[r]-cnt[r]-future[j]) for r in range(j+1)]
        if any(l>u for l,u in zip(lo,ub)) or not sum(lo)<=width[j]<=sum(ub):
            return
        bounds = ([a[j-1]-a[j]+sum(prev[:r]) for r in range(j+1)]
                  if j else [width[j]])
        x = [0]*5
        def alloc(r,left):
            if left>bounds[r]:
                return
            if r==0:
                if lo[0]<=left<=ub[0]:
                    x[0]=left
                    row(j+1,x,tuple(t+u for t,u in zip(cnt,x)))
                return
            for z in range(max(lo[r],left-sum(ub[:r])),
                           min(ub[r],left-sum(lo[:r]))+1):
                x[r]=z
                alloc(r-1,left-z)
                if count>=cap:
                    return
        alloc(j,width[j])
    row(0,(0,)*5,(0,)*5)
    return count

assert all(lr(*parts(k))==lr(*canonical(*parts(k)))==1 for k in atoms)
b = ((4,2,0,0,0),(3,2,1,1,0),(6,3,2,1,1))
assert lr(*b)==lr(*canonical(*b))==3
hist = Counter()
miss = []
ordered = sorted(tests,key=lambda k:(sum(parts(k)[2]),k))
for i,k in enumerate(ordered,1):
    p = parts(k)
    c = lr(*canonical(*p))
    if i%197==1:
        assert c==lr(*p)
    for typ,(S,D) in tests[k].items():
        hist[typ,c]+=1
        lower = {"rank1":2,"rank2":3,"high":4,"doubled_shared":4}[typ]
        if c<lower:
            assert c==lr(*p)
            miss.append((typ,p,c,S,D))
    if i%20000==0:
        print("progress",i,"seconds",round(monotonic()-clock,1),flush=True)
    if monotonic()-clock>265:
        break
print("Completed",i,"of",len(ordered),"distinct boundaries; LR counts capped at four:",
      sorted(hist.items()))
print("Below proposed dimension-dependent lower bounds:",len(miss),miss[:25])
print("Compact atom list:",
      [".".join("".join(map(str,p)) for p in parts(k)) for k in atoms])
```
