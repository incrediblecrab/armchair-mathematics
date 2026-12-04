```python
from itertools import product, permutations
from collections import Counter, deque
from functools import lru_cache

C = range(4)
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
pool, ids = [], {}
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
    if key not in ids:
        ids[key]=len(pool); pool.append(key)
    return ids[key]

@lru_cache(None)
def append(A,B,t):
    by = [[] for _ in C]
    for s,r,z,w,u,v in pool[B]:
        by[s].append((r,z,w,u,v))
    return intern((l,r,x,w,p|u,q|v)
                  for l,s,x,y,p,q in pool[A] for r,z,w,u,v in by[s]
                  if (y|z).bit_count()>=t)

def v1(d,e):
    rows = []
    for l,r in product(C,repeat=2):
        c = [0,e,l,r]
        N = [{2,3},{2,3},{0,1},{0,1}]
        if d>=0:
            N[2].add(3); N[3].add(2)
        for k in (0,1):
            if d>=0 and d&(1<<k):
                if len({c[k],l,r})!=3:
                    break
                for i in (k,2,3):
                    N[i].add(len(c))
                c.append(6-c[k]-l-r)
        else:
            p,q,x,y = (sum(1<<j for j in {c[i] for i in nn}) for nn in N)
            rows.append((l,r,x,y,p,q))
    return intern(rows)

maps = [(f,tuple(sum(1<<f[i] for i in C if (m>>i)&1) for m in range(16)))
        for f in permutations(C)]
@lru_cache(None)
def transpose(A,B):
    # Old V poles become H terminals. Rename the entire assignment once,
    # including its four masks, to normalize the NEW poles.
    rows = [[],[]]
    for e,J in enumerate((A,B)):
        for l,r,x,y,p,q in pool[J]:
            for f,m in maps:
                if f[l]==0 and f[r] in (0,1):
                    rows[f[r]].append((f[0],f[e],m[p],m[q],m[x],m[y]))
    return tuple(intern(rr) for rr in rows)

unit = [tuple(v1(d,e) for e in (0,1)) for d in C]
# For H one-edge pieces retain the actual two bare-side bits. Once its
# axial path has >=2 edges, neither H terminal can be bare.
tiles = {(True,True,v1(-1,0),v1(-1,1),1,0):"_"}
def tile(key,name):
    if key not in tiles or len(name)<len(tiles[key]):
        tiles[key]=name
queue = deque()
paths = {}
def push(k,w):
    if k not in paths:
        paths[k]=w
        queue.append(k)
for d,(A,B) in enumerate(unit):
    push((A,B,1),str(d))
ptrans = 0
while queue:
    A,B,n = queue.popleft()
    w = paths[A,B,n]
    tile((False,False,A,B,0,0),"V"+w)
    U,V = transpose(A,B)
    d = int(w[0])
    tile((n==1 and not(d&1),n==1 and not(d&2),U,V,0,int(n==1)),"H"+w)
    for d,(I,J) in enumerate(unit):
        push((append(A,I,3),append(B,J,3),2),w+str(d))
        ptrans += 1
print("Arbitrarily long axis paths: states / transitions / shortest-length histogram:",
      len(paths),ptrans,sorted(Counter(map(len,paths.values())).items()))
print("Structurally tagged cyclic generators:",len(tiles))
print("Representatives:",sorted(tiles.values(),key=lambda x:(len(x),x)))

@lru_cache(None)
def close(A,t):
    return any(l==r and (x|y).bit_count()>=t and p==q==15
               for l,r,x,y,p,q in pool[A])

queue = deque()
words = {}
def pushword(k,w):
    if k not in words:
        words[k]=w
        queue.append(k)
for k,a in tiles.items():
    pushword((*k,1),(a,))
outcomes = Counter()
examples = {}
trans = 0
while queue:
    l,r,A,B,g,h,n = queue.popleft()
    w = words[l,r,A,B,g,h,n]
    if n==3:
        t = 2 if l and r else 3
        k = (g+max(0,h-1),close(A,t),close(B,t))
        outcomes[k] += 1
        examples.setdefault(k,w)
        if not any(k[1:]):
            print("REJECTED:",w,flush=True)
            break
    for (s,z,U,V,d,e),a in tiles.items():
        G,H = g+d,h+e
        if G+max(0,H-1)>1:
            continue
        t = 2 if r and s else 3
        pushword((l,z,append(A,U,t),append(B,V,t),G,H,min(3,n+1)),w+(a,))
        trans += 1
print("Cyclic states / transitions / pending:",len(words),trans,len(queue))
print("Shortest-number-of-sectors histogram:",sorted(Counter(map(len,words.values())).items()))
print("Closed states (quadrangles, equal, unequal), counts and shortest examples:")
for k in sorted(outcomes):
    print(k,outcomes[k],examples[k])
print("Single-pole relations interned:",len(pool))
```
