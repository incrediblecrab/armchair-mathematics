```python
from itertools import combinations as comb, combinations_with_replacement as cwr, product, permutations
from functools import reduce, lru_cache
from operator import or_, and_
from collections import defaultdict, Counter, deque
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def ispath(rows, I):
    s = sum(1 << v for v in I)
    ds = [(rows[v] & s).bit_count() for v in I]
    if sorted(ds) != [1,1,2,2,2,2]:
        return False
    seen = 1 << I[ds.index(1)]
    for _ in range(5):
        seen |= reduce(or_, (rows[v] & s for v in bits(seen)), 0)
    return seen == s

# Independent near-miss certificates for the three saved SAT models.
examples = [
[524514,261893,278410,147284,573480,983057,65545,261893,267918,802190,801678,272014,272270,269966,146,131218,524514,557226,540452,460337],
[67554,2029573,3080202,1064916,1032232,3145745,3033097,3033097,972809,972809,3051529,3245002,3229450,3080202,2102226,2101010,14357,1058774,1058774,1058774,923690,64740],
[4065250,10245,12701834,75604,16654120,16769041,12621833,10245,127001,127001,127001,82130,26452,16652202,12459812,4065124,8261420,16638001,16506929,13099057,15196209,14147633,4137076,4087924]]
def finite(N,k):
    n = len(N)
    F = np.uint32((1<<n)-1)
    H = np.array(N,dtype=np.uint32)
    S = np.full((n,)*k,F)
    for a in range(k):
        dims = [1]*k
        dims[a] = n
        S &= F ^ H.reshape(dims)
    hist = []
    tabs = []
    for h in range(0,n,8):
        tab = np.zeros(256,dtype=np.uint32)
        for t in range(1,256):
            v = h+(t & -t).bit_length()-1
            tab[t] = tab[t & (t-1)] | (H[v] if v<n else np.uint32(0))
        tabs.append(tab)
    while True:
        hist.append(int(np.count_nonzero(S)))
        P = reduce(or_, (t[(S>>(8*i))&255] for i,t in enumerate(tabs)))
        for a in range(k):
            O = P.swapaxes(0,a)
            Z = np.empty_like(O)
            for v,mask in enumerate(N):
                Z[v] = np.bitwise_and.reduce(O[list(bits(mask))],axis=0)
            P = Z.swapaxes(0,a)
        T = P & S
        if np.array_equal(T,S):
            return hist
        S = T

for g in examples:
    n = len(g)
    N = [a | 1<<i for i,a in enumerate(g)]
    gamma = next(k for k in range(1,7) if any(reduce(or_,(N[v] for v in c))==(1<<n)-1
                                              for c in comb(range(n),k)))
    print("sample",n,"induced P6",sum(ispath(g,I) for I in comb(range(n),6)),
          "gamma",gamma,"nonempty ordered cop-placement rows by round for k=1,2,3",
          [finite(N,k) for k in (1,2,3)],flush=True)

# Branch on actual permanently safe robber witnesses. If such a witness is
# pinned later, it MUST remain safe in the new, less permissive relaxation.
B0 = (0,1,2,4,8,17,9)
def adj(B):
    g = list(B)
    for v,m in enumerate(B):
        for i in bits(m):
            g[i] |= 1<<v
    return g

T0 = sum(1<<t for t in range(128) if t&63 and
         not any(ispath(adj(B0+(t,)),I) for I in comb(range(8),6)))
assert T0.bit_count()==86

def code(B,I):
    return sum(((B[j]>>i)&1)<<k for k,(i,j) in
               enumerate((i,j) for z,j in enumerate(I) for i in I[:z]))

# Forbidden projection pairs on four pins for two labeled new vertices.
bad = defaultdict(lambda: defaultdict(lambda:[set(),set()]))
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    B = [0]*6
    for a,b in zip(p,p[1:]):
        a,b = sorted((a,b))
        B[b] |= 1<<a
    bad[code(B,range(4))][B[4]][B[5]>>4].add(B[5]&15)
assert sum(len(z) for d in bad.values() for xy in d.values() for z in xy)==360

@lru_cache(None)
def cols(n):
    F = (1<<(1<<n))-1
    return tuple(F//((1<<(2<<i))-1)*(((1<<(1<<i))-1)<<(1<<i)) for i in range(n))

@lru_cache(None)
def groups(n,I):
    g = [(1<<(1<<n))-1]
    for i in I:
        h = cols(n)[i]
        g = [a & ~h for a in g]+[a & h for a in g]
    return tuple(g)

@lru_cache(12)
def analyze(B,U):
    n = len(B)
    ts = list(bits(U))
    hi = [U]*(1<<n)
    lo = hi.copy()
    for I in comb(range(n),4):
        d = bad.get(code(B,I))
        if not d:
            continue
        grp = groups(n,I)
        for a,(x,y) in d.items():
            src = U & grp[a]
            if not src:
                continue
            xx = reduce(or_,(grp[j] for j in x),0) & U
            yy = reduce(or_,(grp[j] for j in y),0) & U
            if xx or yy:
                for t in bits(src):
                    lo[t] &= ~xx
                    hi[t] &= ~yy

    N = [g | 1<<i for i,g in enumerate(adj(B))]
    pins = (1<<n)-1
    V = pins | (U<<n)
    M = [0]*(n+(1<<n))
    for j in range(n):
        M[j] = N[j] | ((cols(n)[j] & U)<<n)
    for t in ts:
        M[n+t] = t | ((hi[t] | 1<<t)<<n)
    triples = list(cwr(range(n),3))
    idx = {c:i for i,c in enumerate(triples)}
    dest = [tuple({idx[tuple(sorted(d))] for d in product(*(tuple(bits(N[x])) for x in c))})
            for c in triples]
    S = [V & ~(M[a]|M[b]|M[c]) for a,b,c in triples]
    while all(S):
        pre = {s:reduce(or_,(M[v] for v in bits(s)),0) for s in set(S)}
        P = [pre[s] for s in S]
        X = [s & reduce(and_,(P[j] for j in ds)) for s,ds in zip(S,dest)]
        if S == X:
            break
        S = X
    return triples,idx,dest,S,M,lo,hi

start = monotonic()
deadline = start+230
queue = deque([(B0,T0,frozenset(),())])
stats = Counter()
rootstats = defaultdict(Counter)
splits = []
MAXPINS = 12
closed_example = None
while queue and monotonic()<deadline:
    B,U,req,branch = queue.popleft()
    n = len(B)
    R = rootstats[branch[:1]]
    cs,idx,ds,S,M,lo,hi = analyze(B,U)
    def end(label):
        stats[(n,label)] += 1
        R[label] += 1
    if 0 in S:
        end("winning opening")
        if closed_example is None:
            closed_example = (B,cs[S.index(0)],branch)
        continue
    if any(not (S[idx[c]]>>r)&1 for c,r in req):
        end("required safety impossible")
        continue
    # Every initial triple needs a safe robber. Each already committed safe
    # state needs a safe successor against every legal simultaneous cop move.
    # Combine these necessary disjunctions; unit pinned replies cost no split.
    req = set(req)
    accounted = defaultdict(int)
    for c,r in req:
        accounted[idx[c]] |= 1<<r
    pending = deque(enumerate(S))
    for c,r in req:
        pending.extend((j,M[r]&S[j]) for j in ds[idx[c]])
    choices = []
    failed = False
    while pending:
        j,s = pending.popleft()
        if s & accounted[j]:
            continue
        if not s:
            failed = True
            break
        if s & (s-1)==0 and s.bit_length()<=n:
            r = s.bit_length()-1
            req.add((cs[j],r))
            accounted[j] |= s
            pending.extend((k,M[r]&S[k]) for k in ds[j])
        else:
            choices.append((j,s))
    if failed:
        end("no safe reply")
        continue
    choices = [(j,s) for j,s in choices if not s & accounted[j]]
    if not choices:
        print("PINNED HIT",B, "safe relation",sorted(req),
              "P6 count",sum(ispath(adj(B),I) for I in comb(range(n),6)),flush=True)
        break
    pins = (1<<n)-1
    j,s = min(choices,key=lambda js:(bool(js[1]&pins),js[1].bit_count(),js[0],js[1]))
    alternatives = list(bits(s))
    if (n>=MAXPINS and s>>n) or len(alternatives)>40 or len(queue)>18000:
        end("open at resource cap")
        continue
    req = frozenset(req)
    end("split")
    if len(branch)<2:
        splits.append((branch,cs[j],[("pin",v) if v<n else ("type",v-n) for v in alternatives]))
    for v in alternatives:
        c = cs[j]
        if v<n:
            child = B,U,req|{(c,v)}
            label = (c,"pin",v)
        else:
            t = v-n
            # q's new highest mask bit is its edge to the new pin t.
            child = B+(t,),lo[t] | (hi[t]<<(1<<n)),req|{(c,n)}
            label = (c,"type",t)
        queue.append((*child,branch+(label,)))
else:
    print("witness branching:", "queue exhausted" if not queue else "time limit",
          "unprocessed",len(queue),flush=True)
print("first two branching levels:",splits,flush=True)
print("nodes by pin count and result:", sorted(stats.items()),flush=True)
print("root-branch results:",[(k,dict(v)) for k,v in rootstats.items()],flush=True)
print("first core with a universally winning pinned opening"
      " (lower-triangle rows, placement, branch):",closed_example,flush=True)
```
