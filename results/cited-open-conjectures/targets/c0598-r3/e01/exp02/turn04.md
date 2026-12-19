```python
from collections import Counter

F = (1 << 10) - 1
def orbit(x,y):
    x,y = min(x,y),max(x,y)
    if y < 6: return min(y-x,6+x-y)
    if x < 6: return 7 if y == 9 else 4+(y-6-x)%3
    if y < 9: return 8+int(x!=y)
    return 10+int(x==9)

def rows(mask):
    return [sum(1<<j for j in range(10) if mask & (1<<orbit(i,j)))
            for i in range(10)]

def unions(row):
    a = [0]*1024
    for s in range(1,1024):
        b = s & -s
        a[s] = a[s^b] | row[b.bit_length()-1]
    return a

inner = rows(0x412)
closed = unions([v | (1<<i) for i,v in enumerate(inner)])
sets = sorted(range(1024),key=int.bit_count)
dom = [next(s for s in sets if q & ~closed[s] == 0) for q in range(1024)]

def bound(cross):
    # Simpler certificate: dominate the entire remaining part of the robber's
    # frame, with no component decomposition needed.
    out = [(14,None),(14,None)]
    u = unions(cross)
    for s in sets:
        if s.bit_count() >= out[1][0]: break
        I, E = F ^ closed[s], F ^ u[s]
        if u[I] & E: continue
        b = s.bit_count()+max(dom[I].bit_count(),dom[E].bit_count())
        if b < out[0][0]:
            out[0] = b,s
        if not (u[E] & E) and b < out[1][0]:
            out[1] = b,s
    assert out[0][0] <= out[1][0] <= 13
    return out

def path(n,cross,t):
    A = [sum((inner[x] if j==f else cross[x]) << (10*j) for j in range(n))
         for f in range(n) for x in range(10)]
    full = (1<<(10*n))-1
    def dfs(p, free, top):
        if len(p)==t:
            assert len(set(p)) == t
            assert all(((A[x]>>y)&1)==(j==i+1)
                       for i,x in enumerate(p) for j,y in enumerate(p) if j>i)
            return p
        x = p[-1]
        cand = A[x] & free & ((1<<(10*min(n,top+2)))-1)
        nxt = free & ~(A[x] | (1<<x))
        while cand:
            b = cand & -cand
            cand ^= b
            y = b.bit_length()-1
            q = dfs(p+(y,),nxt,max(top,y//10))
            if q: return q
    for x in (0,6,9):
        q = dfs((x,),full^(1<<x),0)
        if q: return q

hist = Counter()
cert2, cert_tail = Counter(), Counter()
extras = []
worst = (0,None)
for m in range(1,4096):
    cross = rows(m)
    (b2,s2),(bt,st) = bound(cross)
    hist[bt] += 1
    memo = {}
    def get(n,t):
        if (n,t) not in memo: memo[n,t] = path(n,cross,t)
        return memo[n,t]
    if b2 <= 4: cert2["at most 4 cops"] += 1
    elif get(2,b2+2): cert2["induced P_(bound+2) at width 2"] += 1
    elif not get(2,6): cert2["P6-free, settled at k=6"] += 1
    else: extras.append(("width 2",hex(m),b2))
    if bt <= 4: cert_tail["at most 4 cops"] += 1
    elif get(2,bt+2): cert_tail["induced P_(bound+2) already at width 2"] += 1
    elif get(3,bt+2): cert_tail["induced P_(bound+2) first at width 3"] += 1
    elif not get(6,6): cert_tail["P6-free at all widths, settled at k=6"] += 1
    else: extras.append(("width >=3",hex(m),bt))
    if bt>worst[0]:
        p = get(2,bt+2) or get(3,bt+2)
        worst = bt,(hex(m),hex(st),p)

print("simplified all-width guard bound histogram",sorted(hist.items()))
print("k>=7 width 2 certificates",dict(cert2))
print("k>=7 width >=3 certificates",dict(cert_tail))
print("exceptions to simplified certificates",len(extras),extras[:150])
print("largest simplified bound: (bound, (mask, stationary type set, induced path))",worst)
```
