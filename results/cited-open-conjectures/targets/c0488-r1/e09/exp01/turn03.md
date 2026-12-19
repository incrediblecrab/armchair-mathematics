```python
from itertools import product, combinations, combinations_with_replacement
from functools import cache
from math import comb
from collections import Counter

g = (1,5,9,10,11,6,2)

def at(h,i):
    return h[i] if 0 <= i < len(h) else 0

def trim(h):
    h = list(h)
    while h and not h[-1]:
        h.pop()
    return tuple(h)

def le(h,k):
    return all(x <= at(k,i) for i,x in enumerate(h))

@cache
def U(v,q):
    if not v:
        return (1,)
    return tuple(sum((-1)**(a+b)*comb(q,a)*comb(v-q,b)*comb(v-1+i-2*a-3*b,v-1)
                     for a in range(q+1) for b in range(v-q+1) if 2*a+3*b<=i)
                 for i in range(2*v-q+1))

@cache
def mac_upper(n,i):
    ans = 0
    for j in range(i,0,-1):
        if not n:
            break
        k = max(t for t in range(j,j+n) if comb(t,j)<=n)
        n -= comb(k,j)
        ans += comb(k+1,j+1)
    assert n == 0
    return ans

@cache
def growth_ok(h):
    return not h or (h[0]==1 and all(
        at(h,i+1) <= mac_upper(h[i],i) - (i>=2 and h[i]>0)
        for i in range(1,len(h))))

@cache
def admissible(h):
    todo = [(4,0,h)]
    seen = set()
    while todo:
        v,q,x = state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        u = U(v,q)
        if not le(x,u):
            return False
        linked = trim(u[i]-at(x,len(u)-1-i) for i in range(len(u)))
        for y in (x,linked):
            if not growth_ok(y):
                return False
            if not y:
                continue
            e = at(y,1)
            if e<v:
                todo.append((e,max(0,q-v+e),y))
            elif q==0 and at(y,2)<comb(v+1,2):
                todo.append((v,1,y))
    return True

opts = []
nraw = 0
for tail in product(*(range(n+1) for n in g[2:])):
    b = trim((1,4)+tail)
    c = trim(g[i]-at(b,i) for i in range(1,len(g)))
    assert all(at(g,i)==at(b,i)+at(c,i-1) for i in range(len(g)+1))
    if le(c,g) and admissible(b) and admissible(c):
        opts.append((b,c))
    nraw += 1
print("unpruned tails, admissible orientations:", nraw,len(opts))
print("one-way, both ways, diagonal:",
      sum(le(c,e) for b,c in opts for e,p in opts),
      sum(le(c,e) and le(p,b) for b,c in opts for e,p in opts),
      sum(le(c,b) for b,c in opts))
print("oriented (b2,b3,b4),(c2,c3,c4) projections and counts:")
print(sorted(Counter((tuple(at(b,i) for i in (2,3,4)),tuple(at(c,i) for i in (2,3,4)))
                     for b,c in opts).items()))

def obstructs(D):
    return not any(all(at(c,i)<=at(e,i) and at(p,i)<=at(b,i) for i in D)
                   for b,c in opts for e,p in opts)
for k in range(1,7):
    blocks = [D for D in combinations(range(1,7),k) if obstructs(D)]
    if blocks:
        print("smallest sets of degrees certifying incompatibility:",blocks)
        break

for w in sorted(product(range(5),repeat=5),key=lambda w:(sum(w),w)):
    gaps = [sum(z*(at(c,i)-at(b,i)) for i,z in enumerate(w,1)) for b,c in opts]
    if min(gaps)>0:
        print("weight in degrees 1..5, gap histogram:",w,sorted(Counter(gaps).items()))
        break
else:
    print("no uniform separating weight in this box")

# Characteristic-free check that the six rational-normal-quartic binomials
# already present its coordinate ring through the degrees used.
pairs = list(combinations_with_replacement(range(5),2))
moves = [(x,y) for x in pairs for y in pairs if x<y and sum(x)==sum(y)]
print("quadratic binomial moves:", moves)
for d in (2,3,4):
    mon = list(combinations_with_replacement(range(5),d))
    parent = {u:u for u in mon}
    def root(u):
        while parent[u]!=u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    for x,y in moves:
        for t in combinations_with_replacement(range(5),d-2):
            u,v = tuple(sorted(x+t)),tuple(sorted(y+t))
            parent[root(u)] = root(v)
    classes = {root(u) for u in mon}
    assert len(classes)==len({sum(u) for u in mon})==4*d+1
    print("degree, monomials, quotient dimension:",d,len(mon),len(classes))
```
