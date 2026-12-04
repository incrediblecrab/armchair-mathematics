```python
from itertools import product
from functools import lru_cache
from collections import Counter, deque
from time import monotonic

C = range(4)
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
pool, index = [], {}
def intern(rows):
    by = {}
    for l,r,x,y,p,q in rows:
        m = sat[x] | (sat[y]<<4) | (sat[p]<<8) | (sat[q]<<12)
        by.setdefault((l,r),set()).add(m)
    out = []
    for (l,r),ms in sorted(by.items()):
        best = []
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            if not any((m&b)==m for b in best):
                best.append(m)
        out.extend((l,r,m&15,(m>>4)&15,(m>>8)&15,m>>12) for m in sorted(best))
    key = tuple(out)
    if key not in index:
        index[key] = len(pool)
        pool.append(key)
    return index[key]

def letter(a):
    N = [set() for _ in range(4)]
    def edge(x,y):
        N[x].add(y); N[y].add(x)
    for x,y in product((0,1),(2,3)):
        edge(x,y)
    marks = []
    if a!="_":
        i,j,s,t = (2,3,0,1) if a[0]=="V" else (0,1,2,3)
        ds = tuple(map(int,a[1:]))
        path = [i]+list(range(4,3+len(ds)))+[j]
        N.extend(set() for _ in ds[1:])
        for x,y,d in zip(path,path[1:],ds):
            edge(x,y)
            for k,z in enumerate((s,t)):
                edge(x,z); edge(y,z)
                if d & (1<<k):
                    marks.append((x,y,z))
    core = len(N)
    for tri in marks:
        m = len(N); N.append(set())
        for x in tri:
            edge(m,x)
    ans = []
    for q in (0,1):
        rows = []
        for free in product(C,repeat=core-2):
            c = [0,q,*free]
            if any(len({c[i] for i in tri})!=3 for tri in marks):
                continue
            c.extend(6-sum(c[i] for i in tri) for tri in marks)
            masks = [sum(1<<j for j in {c[v] for v in nn}) for nn in N]
            if all(masks[v].bit_count() >= min(3,len(N[v])) for v in range(4,core)):
                rows.append((c[2],c[3],masks[2],masks[3],masks[0],masks[1]))
        ans.append(intern(rows))
    return (len(N[2])==2,len(N[3])==2,*ans,int(a=="_"),int(a.startswith("H") and len(a)==2))

@lru_cache(None)
def append(A,B,t):
    by = [[] for _ in C]
    for s,r,z,w,u,v in pool[B]:
        by[s].append((r,z,w,u,v))
    return intern((l,r,x,w,p|u,q|v)
                  for l,s,x,y,p,q in pool[A] for r,z,w,u,v in by[s]
                  if (y|z).bit_count()>=t)

@lru_cache(None)
def close(A,t):
    return any(l==r and (x|y).bit_count()>=t and p==q==15
               for l,r,x,y,p,q in pool[A])

names = ["_"]+[a+"".join(map(str,d)) for a in "VH" for k in (1,2)
               for d in product(C,repeat=k)]
letters = {}
for a in names:
    letters.setdefault(letter(a),a)
todo = deque()
words = {}
for gen,a in letters.items():
    state = (*gen,1)
    words[state] = (a,)
    todo.append(state)
levels = Counter()
outcomes = Counter()
attempts = 0
bad = None
t0 = monotonic()
while todo and bad is None and monotonic()-t0 < 230:
    state = todo.popleft()
    l,r,A,B,g,h,n = state
    w = words[state]
    levels[len(w)] += 1
    if n==3:
        # The K_{2,n} sectors give a specified sphere embedding. Keep one
        # direct PQ edge if any; removing each redundant copy merges its
        # two incident triangles into a quadrangle in its own sector.
        # Only test triangulations or exactly one quadrangular outer face.
        assert g+max(0,h-1)<=1
        t = 2 if l and r else 3
        pair = close(A,t),close(B,t)
        outcomes[(g+max(0,h-1),pair)] += 1
        if not any(pair):
            bad = w
            break
    for (s,z,U,V,d,e),a in letters.items():
        G,H = g+d,h+e
        if G+max(0,H-1)>1:
            continue
        t = 2 if r and s else 3
        nxt = (l,z,append(A,U,t),append(B,V,t),G,H,min(3,n+1))
        attempts += 1
        if nxt not in words:
            words[nxt] = w+(a,)
            todo.append(nxt)
print("alphabet, structurally tagged generators:",len(names),len(letters))
print("states discovered, pending, transitions examined:",len(words),len(todo),attempts)
print("processed shortest-word lengths:",sorted(levels.items()))
print("closed state counts (quadrangles, (equal,unequal)):",sorted(outcomes.items()))
print("first double rejection:",bad)
print("single-pole relations, compositions:",len(pool),append.cache_info())
print("seconds:",round(monotonic()-t0,2))
```
