```python
from collections import Counter
from functools import lru_cache
from time import monotonic

start = monotonic()
atoms = list(map(int, """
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
def parts(k):
    z = tuple((k >> (7*i)) & 127 for i in range(15))
    return z[:5],z[5:10],z[10:]
def flag(k):
    a,b,v = parts(k)
    return v[0],(a,b,tuple(v[0]-x for x in reversed(v)))
def euler(f,g):
    p,A = f
    q,B = g
    return p*q+sum(x*(y-z) for a,b in zip(A,B)
                   for x,y,z in zip(a,b,(q,)+b[:-1]))
N = len(atoms)
full = (1<<N)-1
F = list(map(flag,atoms))
E = [[int(i==j)-euler(f,g) for j,g in enumerate(F)] for i,f in enumerate(F)]
out = [sum(1<<j for j,x in enumerate(row) if x) for row in E]
two = [sum(1<<j for j,x in enumerate(row) if x==2) for row in E]
inc = [sum(1<<i for i in range(N) if E[i][j]) for j in range(N)]
assert Counter(x for row in E for x in row if x)=={1:750,2:59}
assert all(not E[i][i] for i in range(N))
assert all(sum(z[r] for k in atoms for z in [sum(parts(k),())])*2<128
           for r in range(15))

def ids(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S ^= b
@lru_cache(None)
def rank(S):
    return 1-S.bit_count()+sum((out[i]&S).bit_count()+(two[i]&S).bit_count()
                               for i in ids(S))
def ear(S):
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
    for P in ear(S):
        H = S|P
        if rank(H)>=3:
            high.add(H)
        elif H not in low:
            low.add(H)
            todo.append(H)
print("Strong low supports by (size,rank):",
      sorted(Counter((s.bit_count(),rank(s)) for s in low).items()),flush=True)
print("High frontier by size:",sorted(Counter(s.bit_count() for s in high).items()),flush=True)

# Inclusion pruning applies to the all-ones frontier, not to the
# shared-path multiplicity tests constructed separately below.
minimal = []
buckets = [[] for _ in atoms]
for S in sorted(high,key=lambda s:(s.bit_count(),s)):
    if any((H&S)==H for i in ids(S) for H in buckets[i]):
        continue
    minimal.append(S)
    j = min(ids(S),key=lambda i:len(buckets[i]))
    buckets[j].append(S)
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
print("Distinct test boundaries",len(tests),"by test category",
      Counter(t for ts in tests.values() for t in ts),flush=True)

def lr(k,cap=4):
    a,m,v = parts(k)
    assert sum(a)+sum(m)==sum(v)
    if sum(a)<sum(m):
        a,m=m,a
    width = [v[j]-a[j] for j in range(5)]
    assert min(width)>=0
    future = [sum(width[j+1:]) for j in range(5)]
    count = 0
    def row(j,prev,cnt):
        nonlocal count
        if j==5:
            assert cnt==m
            count+=1
            return
        # ub enforces ballotness for the worst prefix of this row for
        # each letter. lo reserves enough letters to reach final content.
        ub = [min(m[r]-cnt[r], cnt[r-1]-cnt[r] if r else width[j])
              for r in range(j+1)]
        lo = [max(0,m[r]-cnt[r]-future[j]) for r in range(j+1)]
        if any(l>u for l,u in zip(lo,ub)) or not sum(lo)<=width[j]<=sum(ub):
            return
        # For each r, the last column reached by entries <=r must fit
        # above either the inner shape or a strictly smaller entry.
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

assert all(lr(k)==1 for k in atoms)
b = ((4,2,0,0,0),(3,2,1,1,0),(6,3,2,1,1))
assert lr(sum(x<<(7*i) for i,x in enumerate(sum(b,()))))==3
hist = Counter()
miss = []
ordered = sorted(tests,key=lambda k:(sum(parts(k)[2]),k))
for i,k in enumerate(ordered,1):
    c = lr(k)
    for typ,(S,D) in tests[k].items():
        hist[typ,c]+=1
        lower = {"rank1":2,"rank2":3,"high":4,"doubled_shared":4}[typ]
        if c<lower:
            miss.append((typ,parts(k),c,S,D))
    if i%10000==0:
        print("progress",i,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>265:
        break
print("Completed",i,"of",len(ordered),"distinct boundaries; LR counts capped at four:",
      sorted(hist.items()))
print("Below proposed dimension-dependent lower bounds:",len(miss),miss[:25])
print("Compact reproducible atom list (five digits per partition):",
      [".".join("".join(map(str,p)) for p in parts(k)) for k in atoms])
```
