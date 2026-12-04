```python
from collections import Counter

F = 1023
def orbit(x,y):
    x,y = sorted((x,y))
    if y < 6: return min(y-x,6-y+x)
    if x < 6: return 7 if y == 9 else 4+(y-6-x)%3
    if y < 9: return 8+int(x!=y)
    return 11 if x==9 else 10

def rows(m):
    return [sum(1<<y for y in range(10) if m>>orbit(x,y)&1) for x in range(10)]

def unions(row):
    u = [0]*1024
    for s in range(1,1024):
        t = s & -s
        u[s] = u[s^t] | row[t.bit_length()-1]
    return u

inside = rows(0x412)
closed = unions([v | (1<<i) for i,v in enumerate(inside)])
nb = unions(inside)
by_size = sorted(range(1024),key=int.bit_count)
dom = [next(s.bit_count() for s in by_size if closed[s]&q == q) for q in range(1024)]
def component_cost(q):
    worst = 0
    while q:
        c = q & -q
        while (v := c | (nb[c]&q)) != c:
            c = v
        worst = max(worst, dom[c])
        q ^= c
    return worst
cost = [component_cost(q) for q in range(1024)]
assert dom[F] == 3

def guard_bounds(cross):
    u = unions(cross)
    b2 = bt = 13
    for s in by_size:
        count = s.bit_count()
        if count >= bt: break
        # Stationary cops S in frame 0. Residual types I in frame 0,
        # E in any other frame. A safe robber never enters N[S].
        I,E = F^closed[s], F^u[s]
        if u[I]&E: continue
        b = count + max(cost[I],cost[E])
        b2 = min(b2,b)
        if not u[E]&E:
            bt = min(bt,b)
    return b2,bt

def path_cap(n,cross,cap):
    copies = sum(1<<(10*j) for j in range(n))
    A = [(v<<(10*j)) | (cross[x]*(copies^(1<<(10*j))))
         for j in range(n) for x,v in enumerate(inside)]
    allow = [(1<<(10*min(n,f+2)))-1 for f in range(n)]
    best = 1
    def dfs(x,free,top,d):
        nonlocal best
        if d > best: best = d
        if d == cap: return True
        cand = A[x]&free&allow[top]
        remain = free & ~(A[x] | (1<<x))
        while cand:
            v = cand & -cand
            cand ^= v
            y = v.bit_length()-1
            if dfs(y,remain,max(top,y//10),d+1): return True
        return False
    for x in (0,6,9):
        if dfs(x,((1<<(10*n))-1)^(1<<x),0,1): break
    return best

hist2, histt = Counter(), Counter()
out2, outt = [], []
for m in range(1,4096):
    cross = rows(m)
    b2,bt = guard_bounds(cross)
    hist2[b2] += 1
    histt[bt] += 1
    if bt <= 4: continue
    # c <= b leaves only k <= b+2. An induced path at width n
    # persists at every greater width. k=6 was settled separately.
    L2 = path_cap(2,cross,bt+2)
    if L2 >= bt+2: continue
    if b2 > 4 and 5 < L2 < b2+2:
        out2.append((m,max(7,L2+1),b2+2))
    L3 = path_cap(3,cross,bt+2)
    if L3 >= bt+2: continue
    if L3 == 5 and path_cap(6,cross,6) == 5: continue
    outt.append((m,max(7,L3+1),bt+2))

print("one-frame guard upper bounds, width 2:",sorted(hist2.items()))
print("one-frame guard upper bounds, all widths >=3:",sorted(histt.items()))
for name,records in [("width 2",out2),("width >=3",outt)]:
    groups = {}
    for m,lo,hi in records:
        groups.setdefault((lo,hi),[]).append(m)
    print(name,"remaining mask count",len(records),"target ranges:",
          {k:len(v) for k,v in sorted(groups.items())})
    for key,ms in sorted(groups.items()):
        print(name,key,"masks", " ".join(f"{m:03x}" for m in ms[:300]),
              "..." if len(ms)>300 else "")
```
