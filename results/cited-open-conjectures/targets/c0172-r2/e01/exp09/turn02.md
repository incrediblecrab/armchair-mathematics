```python
from itertools import product
from collections import Counter

def expanded(w):
    # Build edges before contraction. Rows I,M,O are numbered 0,1,2.
    n = len(w)
    k = 2*n
    H = 3*k
    def vertex(r, j):
        return r*k + j % k
    edges = []
    for j in range(k):
        for r in range(3):
            edges.append((vertex(r,j), vertex(r,j+1)))
        for r in range(2):
            edges.append((vertex(r,j), vertex(r+1,j)))
    rep = list(range(H+1))
    for t,b in enumerate(w):
        j = 2*t
        m = vertex(1,j+1)
        edges.extend([(H,vertex(0,j)), (vertex(0,j),vertex(0,j+2))])
        for r in (0,2):
            for d in (0,2):
                edges.append((m,vertex(r,j+d)))
        rep[m] = vertex(1,j+2*b)
    adj = {v:set() for v in rep}
    for x,y in edges:
        u,v = rep[x],rep[y]
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return adj,H

def counts(adj,c):
    return {u:len({c[v] for v in ns}) for u,ns in adj.items()}

def passes(adj,s):
    return all(s[v] >= min(3,len(ns)) for v,ns in adj.items())

def template(a):
    n = len(a)
    k = 2*n
    c = {3*k:0}
    for t,x in enumerate(a):
        j = 2*t
        c[j] = c[j+1] = x
        c[k+j] = 0
        c[2*k+j] = c[2*k+j+1] = x % 3 + 1
    return c

for b in (0,1):
    g,h = expanded((b,))
    vs = sorted(set(g)-{h})
    sols = []
    for d in product(range(4),repeat=len(vs)):
        c = dict(zip(vs,d))
        c[h] = 0
        if passes(g,counts(g,c)):
            sols.append(d)
    print("single tile",b,"vertex order",vs,"hub fixed 0; exact solutions",
          len(sols),"first",sols[0])

checked = vertex_checks = 0
for n in range(2,11):
    # One color sequence with no equal cyclic neighbors, using all three
    # letters as soon as the hub has degree at least three.
    a = (1,)+tuple(2 if t % 2 else 3 for t in range(1,n))
    c = template(a)
    min_seen = [4]*6   # even I,M,O; odd I,O; hub
    for w in product(range(2),repeat=n):
        g,h = expanded(w)
        assert set(g)==set(c)
        s = counts(g,c)
        assert passes(g,s), (w,a,s)
        for t in range(n):
            for z,v in enumerate((2*t,2*n+2*t,4*n+2*t,2*t+1,4*n+2*t+1,h)):
                min_seen[z] = min(min_seen[z],s[v])
        checked += 1
        vertex_checks += len(g)
        if w == (1,0,1,0,1,0):
            print("101010 sample: a =",a,"degree/sees histogram",
                  sorted(Counter((len(g[v]),s[v]) for v in g).items()))
    print("length",n,"words",2**n,"minima",min_seen)
print("expanded words checked (length 2..10)",checked,"vertex tests",vertex_checks)
```
