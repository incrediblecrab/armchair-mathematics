```python
from functools import lru_cache
from itertools import zip_longest
from hashlib import sha256
from collections import Counter
from time import monotonic

# Audit the two steps that do not depend on the SAT solver: completeness of
# the profile enumeration and every possible width shortcut in the previous
# bisection runs. Check width results by a full-mask inductive invariant,
# including expired-color histories, rather than by another width argument.
start = monotonic()
def key(xs):
    return tuple(sorted(set(xs)))

@lru_cache(None)
def bits(a):
    return tuple(i for i in range(16) if a >> i & 1)

sub = [sum(1 << h for h in range(16) if h & p == h) for p in range(16)]
sup = [sum(1 << h for h in range(16) if h & p == p) for p in range(16)]

@lru_cache(None)
def enter(a,c):
    return sum(1 << h for h in range(16) if a >> (h|c) & 1)

@lru_cache(None)
def advance(a,c):
    if not c:
        return a
    return sum(1 << h for h in {j|c for j in bits(a)})

@lru_cache(None)
def maxima(a):
    return tuple(h for h in bits(a) if a & sup[h] == 1 << h)

def words(w=(),cnt=()):
    if len(w)==8:
        yield (0,)+w+(0,)
        return
    for j in range(min(4,len(cnt)+1)):
        if j==len(cnt):
            yield from words(w+(1<<j,),cnt+(1,))
        elif cnt[j]==1:
            yield from words(w+(1<<j,),cnt[:j]+(2,)+cnt[j+1:])

@lru_cache(None)
def signature_values(d,X):
    # A positive formula on the exits is an upset of exit signatures,
    # false at the all-zero signature and true at the all-one signature.
    # Start with AND(all exits), and adjoin principal upsets by disjunction.
    buckets = {}
    for h in bits(d):
        s = sum(1 << i for i,t in enumerate(X) if t >> h & 1)
        buckets[s] = buckets.get(s,0) | (1 << h)
    vals = {buckets.get((1 << len(X))-1,0)}
    for s in buckets:
        if s:
            principal = sum(a for t,a in buckets.items() if s & t == s)
            vals |= {v|principal for v in vals}
    return tuple(sorted(vals))

def direct_rows(c):
    prefix = [0]
    for b in c[1:]:
        prefix.append(prefix[-1]|b)
    def rec(g,tailW,tail):
        d = sub[prefix[g]]
        X = key(enter(w,b) & d for b,w in zip(c[g+1:],tailW))
        gap = signature_values(d,X)
        if g==0:
            assert 1 in gap
            yield ((1,),gap)+tail
        else:
            for a in key(v & sup[c[g]] for v in gap):
                yield from rec(g-1,(a,)+tailW,((a,),gap)+tail)
    yield from rec(8,(32767,),((32767,),))

@lru_cache(None)
def closure(X):
    J = set()
    for x in X:
        J |= {x} | {x|y for y in J}
    A = set()
    for x in J:
        A |= {x} | {x&y for y in A}
    return tuple(sorted(A))

def previous_rows(c):
    p = [0]
    for b in c[1:]:
        p.append(p[-1]|b)
    def rec(v,X,tail):
        G = closure(X)
        if not v:
            yield ((1,),G)+tail
            return
        d = sub[p[v-1]]
        for a in key(x & sup[c[v]] for x in G):
            Y = key([x & d for x in X]+[enter(a,c[v]) & d])
            yield from rec(v-1,Y,((a,),G)+tail)
    yield from rec(8,(32767,),((32767,),))

def verify(types,cs,inv,witnesses):
    # Finite certificate independent of how invariants were constructed.
    # Each nonempty state names a winning virtual mask. EVERY exit winning
    # for that mask must send the whole actual mask set to one output bit.
    assert inv[0][0] & 1
    for v,(t,a) in enumerate(types):
        for q,H in enumerate(inv[v]):
            assert H & ~a == 0 and H & (1<<15) == 0
            if not H:
                continue
            x = witnesses[v][q]
            assert a >> x & 1
            for w,(u,b) in enumerate(types):
                if not (u>t or (u==t and (u%2 or u==18))):
                    continue
                if b >> (x|cs[u]) & 1:
                    image = advance(H,cs[u])
                    assert any(image & ~B == 0 for B in inv[w])

def audit_width(c,rows):
    cs = [c[i//2] if not i%2 else 0 for i in range(19)]
    future = [0]*19
    for t in reversed(range(18)):
        future[t] = future[t+1]|cs[t+1]
    viable = [sup[15 ^ f] for f in future]
    checked = Counter()
    stack = [(0,len(rows))]
    while stack:
        lo,hi = stack.pop()
        pools = [set() for _ in range(19)]
        for row in rows[lo:hi]:
            for pool,vals in zip(pools,row):
                pool.update(vals)
        types = [(t,a) for t,z in enumerate(pools) for a in sorted(z)]
        eligible = len(types)<=135 or hi-lo==1
        if eligible:
            reached = 1
            inv,ws = [],[]
            for t,pool in enumerate(pools):
                possible = advance(reached,cs[t])
                add = 0
                for a in sorted(pool):
                    add |= possible & a
                    k = possible & a & viable[t]
                    mx = maxima(k)
                    if len(mx)>2:
                        eligible = False
                        break
                    dead = a & ~viable[t]
                    B = [dead,dead]
                    X = [bits(a)[0] if a else -1]*2
                    for q,x in enumerate(mx):
                        B[q] |= k & sub[x]
                        X[q] = x
                    inv.append(B)
                    ws.append(X)
                if not eligible:
                    break
                reached |= add
        if eligible:
            verify(types,cs,inv,ws)
            checked["certificates"] += 1
            checked["skeletons"] += hi-lo
        elif hi-lo>1:
            mid = (lo+hi)//2
            stack.extend([(mid,hi),(lo,mid)])
        else:
            checked["not_width"] += 1
    return checked

ledger = sha256()
stats = Counter()
wordcounts = []
for i,c in enumerate(words()):
    rows = []
    for direct,old in zip_longest(direct_rows(c),previous_rows(c)):
        assert direct is not None and direct==old
        W = tuple(z[0] for z in direct[::2])
        ledger.update(bytes(c)+b"".join(a.to_bytes(2,"little") for a in W))
        rows.append(direct)
    assert len({tuple(z[0] for z in r[::2]) for r in rows})==len(rows)
    wordcounts.append(len(rows))
    S = audit_width(c,rows)
    assert S["skeletons"]+S["not_width"]==len(rows)
    stats.update(S)
assert len(wordcounts)==105 and sum(wordcounts)==111869
print("independent signature census agrees row-for-row, including every gap alphabet:",
      len(wordcounts),"words,",sum(wordcounts),"skeletons")
print("width-only audit over the entire bisection tree:",dict(stats))
print("canonical skeleton census SHA256 (10 color bytes + 10 little-endian uint16 masks per row):",
      ledger.hexdigest())
# Remove the duplicated partial word 91 from run 5 before combining runs.
sat = 69987-2304+36318
width = 7409-73+532
assert (sat,width,sat+width)==(104001,7868,sum(wordcounts))
print("disjoint final coverage from runs 5 and 6: SAT/replay",sat,
      "width",width,"uncovered",sum(wordcounts)-sat-width)
print("seconds:",round(monotonic()-start,2))
```
