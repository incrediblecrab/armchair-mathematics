```python
from math import comb
from time import monotonic
from sympy import primerange
import numpy as np

n, m = 8280, 8277
start = monotonic()

def bit(k):
    return 1 << k

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def interval(a, b):
    return ((1 << (b-a+1))-1) << a

def runs(ks):
    result = []
    for k in ks:
        if result and result[-1][1] == k-1:
            result[-1][1] = k
        else:
            result.append([k, k])
    return result

# D_4139^2 F(u)=0 mod 4139 for u=0,1,2, so the three bits in
# each row are equal. D_2069^4 F(u) is constant mod 2069 for u=0..4.
# Its values lie in [-8,8], hence their equality is exact.
p, q, s = 4139, 2069, 8273
def row4(mask):
    return tuple(sum((-1)**i * comb(4,i) * ((mask >> (t+i)) & 1)
                     for i in range(5)) % s for t in range(4))

endpairs = [(l,h) for l in range(0,256,2) for h in range(256)
            if (l & 7) == (h >> 5) and row4(l) == row4(h)]
surv = []
for l,h in endpairs:
    possibilities = []
    for u in range(5):
        e = ((l >> u) & 1) + ((h >> (u+3)) & 1)
        centers = [(l >> (u-1)) & 1] if 1 <= u <= 3 else [0,1]
        possibilities.append({(e-4*z+6*c,c) for z in range(3) for c in centers})
    common = set.intersection(*[{v for v,c in opts} for opts in possibilities])
    if common:
        cs = [{c for v,c in opts if v in common} for opts in possibilities]
        surv.append((l,h,sorted(common),cs))
print("8273+p normalized endpoint matches:", len(endpairs),
      "after q:", surv, flush=True)
assert len(surv) == 1 and surv[0][:2] == (0,0) and surv[0][3] == [{0}]*5

live = interval(0,n) ^ (interval(0,7) | interval(8273,8280) | interval(4138,4142))
C = [1]
for k in range(m):
    C.append(C[-1]*(m-k)//(k+1))
primes = list(reversed(list(primerange(97,m+1))))
support = {}
for s in primes:
    a,r = divmod(m,s)
    assert a < s
    block = interval(0,r+3)
    v = 0
    for i in range(a+1):
        v |= block << (i*s)
    support[s] = v

# A group is (union of its possible one-bits, all labeled allowed masks).
# Different groups have disjoint domains; all ungrouped live bits are free.
groups = []
done = set()
history = []
cap = 1 << 18

def parts(s):
    S = live & support[s]
    if not S:
        return None
    touched = [(g,opts) for g,opts in groups if g & S]
    free = S
    for g,_ in touched:
        free &= ~g
    if (1 << free.bit_count()) > cap*cap:
        return None
    items = [opts for g,opts in touched] + [(0,bit(k)) for k in indices(free)]
    if not touched:
        h = len(items)//2
        return S,touched,items[:h],items[h:]
    sides = [[],[]]
    sizes = [1,1]
    for opts in sorted(items,key=len,reverse=True):
        u = int(sizes[1] < sizes[0])
        sizes[u] *= len(opts)
        if sizes[u] > cap:
            return None
        sides[u].append(opts)
    return S,touched,*sides

def join(s, plan):
    global live, groups
    S,touched,L,R = plan
    cols = {k:tuple(((-1 if (k-t)&1 else 1)*C[k-t]) % s
                    if 0 <= k-t <= m else 0 for t in range(4)) for k in indices(S)}
    def keys(side,sign):
        v = np.zeros((1,4),dtype=np.int32)
        for opts in side:
            W = []
            for choice in opts:
                w = [0]*4
                for k in indices(choice & S):
                    c = cols[k]
                    for t in range(4):
                        w[t] += c[t]
                W.append([x%s for x in w])
            v = (v[None,:,:] + np.array(W,dtype=np.int32)[:,None,:]).reshape(-1,4)
        w = ((sign*v)%s).astype(np.uint64)
        return w[:,0] | (w[:,1]<<16) | (w[:,2]<<32) | (w[:,3]<<48)
    A,B = keys(L,1),keys(R,-1)
    perm = np.argsort(A)
    K = A[perm]
    lo = np.searchsorted(K,B,'left')
    hi = np.searchsorted(K,B,'right')
    count = int((hi-lo).sum(dtype=np.int64))
    assert count > 0
    if count > 8192:
        return False
    def decode(side,i):
        val = 0
        for opts in side:
            i,j = divmod(i,len(opts))
            val |= opts[j]
        assert i == 0
        return val
    opts = []
    union = 0
    for j in np.flatnonzero(hi>lo):
        v = decode(R,int(j))
        for i in perm[lo[j]:hi[j]]:
            w = v | decode(L,int(i))
            opts.append(w)
            union |= w
    assert 0 in opts and len(set(opts)) == count
    domain = S
    for g,_ in touched:
        domain |= g
    old = live.bit_count()
    live = (live & ~domain) | union
    groups = [(g,o) for g,o in groups if not (g & S)]
    if count != (1 << union.bit_count()):
        groups.append((union,tuple(opts)))
    rec = (s,S.bit_count(),len(A),len(B),count,old-live.bit_count())
    history.append(rec)
    if len(history)<=12 or count!=1:
        print("join (prime,columns,left,right,matches,new zeros)",rec,flush=True)
    return True

for s in (8269,8263,4133,4129,4127,8243,8237):
    plan = parts(s)
    assert plan is not None and join(s,plan)
    done.add(s)

deferred = set()
while monotonic()-start < 215:
    changed = False
    for s in primes:
        if s in done or s in deferred:
            continue
        plan = parts(s)
        if plan is None:
            continue
        if not join(s,plan):
            deferred.add(s)
            continue
        done.add(s)
        changed = True
        break
    if not changed:
        break

fold = sorted({min(k,n-k) for k in indices(live)})
print("joins",len(history),"max half-table",max(max(r[2:4]) for r in history),
      "live labeled bits",live.bit_count(),"folded",len(fold),
      "groups",[(g.bit_count(),len(o)) for g,o in groups],
      "deferred",sorted(deferred),flush=True)
rr = runs(fold)
print("folded runs",rr if len(rr)<=60 else (rr[:25],rr[-25:]),flush=True)

# Exact upper bound for opposition to one leading bit at radius indexed
# by t, using P(k)=(n-2k)^2-(n-2t+4)^2. Allow both reflected bits
# independently, even when a group would prohibit that.
B = [1]
for k in range(n//2):
    B.append(B[-1]*(n-k)//(k+1))
mult = {k:int(bool(live & bit(k))) + int(k != n-k and bool(live & bit(n-k)))
        for k in fold}
W = [0,0]
V = [0,0]
best_num,best_den,best_t = 0,1,None
failed = []
for t in range(n//2+1):
    k = t-2
    if k in mult:
        j = k&1
        w = mult[k]*B[k]
        W[j] += w
        V[j] += w*(n-2*k)**2
    if t not in mult:
        continue
    a = n-2*t
    root = (a+4)**2
    opp = V[t&1] - root*W[t&1]
    if t-1 in mult:
        opp += mult[t-1]*B[t-1]*(root-(a+2)**2)
    lead = B[t]*(root-a*a)
    assert opp >= 0
    if opp*best_den > best_num*lead:
        best_num,best_den,best_t = opp,lead,t
    if opp >= lead:
        failed.append(t)
print("leading tests",len(fold),"inconclusive",len(failed),
      "inconclusive runs",runs(failed)[:30],
      "max floor(1e9*opposition/leading)",10**9*best_num//best_den,
      "at",best_t,"seconds",round(monotonic()-start,2),flush=True)
```
