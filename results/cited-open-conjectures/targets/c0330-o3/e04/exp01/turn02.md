```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from math import comb, gcd
import sympy as S

# Fixed t=2,3: eliminate over the rationals, a relaxation of the integers.
# No upper cutoffs on d, spoke multiplicities, or the number of row edges.
d,f,h,b = S.symbols("d f h b")
X = S.symbols("x:3")
def B(j): return j*(j-1)//2

def feasible(exprs, vs):
    rows = set()
    for e in exprs:
        c = S.expand(S.sympify(e)).as_coefficients_dict()
        rows.add(tuple(int(c[z]) for z in vs) + (int(c[S.One]),))
    while True:
        clean = set()
        for row in rows:
            if not any(row[:-1]):
                if row[-1] < 0: return False
                continue
            g = reduce(gcd, row, 0)
            clean.add(tuple(a//g for a in row))
        rows = clean
        if not rows: return True
        n = len(next(iter(rows)))-1
        i = min(range(n), key=lambda j:
                sum(r[j]>0 for r in rows)*sum(r[j]<0 for r in rows))
        pos = [r for r in rows if r[i]>0]
        neg = [r for r in rows if r[i]<0]
        drop = lambda r: r[:i]+r[i+1:]
        nxt = {drop(r) for r in rows if not r[i]}
        for u in pos:
            for v in neg:
                nxt.add(drop(tuple(u[i]*z-v[i]*y for y,z in zip(u,v))))
        rows = nxt

assert not feasible([d-h, h-d-1], (d,h))
assert feasible([d-h, h-d, 2*d-1, 1-2*d], (d,h))
survivors = []
tried = Counter()
for t in (2,3):
    for L in range(t+1):
        # If p >= t, (*) and q>=1 bound B(p-t) from above.
        pmax = t-1
        while B(pmax+1-t) <= t+L*L-B(t)-1:
            pmax += 1
        for ps in combinations_with_replacement(range(pmax+1),t-L):
            P = sum(ps)
            if L == 0 and P < 4: continue  # all s outsiders need F-neighbors
            # 2q <= P+2L²-t(t-1)-(t-2)d. When M is empty,
            # s>t implies tau<t, and f<=t(t-1).
            qmax = B(t) if L == t else (P+2*L*L-t*(t-1))//2
            for q in range(1,qmax+1):
                tried[t,L] += 1
                xs = X[:len(ps)]
                vs = (d,f,h,b,*xs)
                R = (t-1)*d+B(t)+q
                eq = [d-(7 if q==1 else t+2), f,h,b, *xs,
                      f+h-b-R, 2*b-h, P+L*L-f,
                      L*d+sum(xs)-h, h-sum(xs)]
                if L == t: eq += [t*(t-1)-f]
                for p,x in zip(ps,xs):
                    eq += [d-p-x, f-p]
                    if p >= t:
                        r = p+1-t
                        eq += [b-B(r)-r*x]
                if not feasible(eq,vs): continue
                survivors.append((t,L,q,ps))
                # Test each asserted identity in both integer directions.
                if L == 0:
                    identities = [f-4,h-2*b,b-d+2,*[x-b for x in xs]]
                elif L == 1:
                    identities = [f-3,h-2*d+2,b-d+1,xs[0]-d+2]
                else:
                    identities = [f-2,h-2*d,b-d]
                for z in identities:
                    assert not feasible(eq+[z-1],vs)
                    assert not feasible(eq+[-z-1],vs)
                if L == 0:
                    # Each spoke row has degree 1, so masks cannot overlap.
                    assert not feasible(eq+[d-sum(xs)],vs)
print("numbers of degree/deficit tuples tested:", dict(tried))
print("all surviving (t,L,q,sorted mandatory F-degrees):",survivors)
assert survivors == [(2,0,1,(2,2)),(2,1,1,(2,)),(2,2,1,())]

# t=1 tree obstructions and t=2 disjoint-mask obstruction projected to
# the vertices a repair could use. These checks are independent of d.
def graph(n,edges):
    g = [set() for _ in range(n)]
    for i,j in edges:
        g[i].add(j); g[j].add(i)
    return g

def common_clique_num(g,i,j):
    Z = g[i]&g[j]
    return max(len(S) for k in range(len(Z)+1) for S in combinations(Z,k)
               if all(v in g[u] for u,v in combinations(S,2)))

# In the star case, two leaves miss colors 0 and 1 and the center
# misses color 2. Other leaves, uncolored isolates, and v cannot be
# common neighbors of the two leaves.
s = 4
W = range(s+1)
a,c,u = s+1,s+2,s+3
g = graph(s+4,list(combinations(W,2))+[(a,c),(u,c)]+
          [(i,j) for i,col in [(a,0),(u,1),(c,2)] for j in W if j!=col])
print("t=1 star: common clique number, required:",common_clique_num(g,a,u),s)
assert common_clique_num(g,a,u)==s-1
# At general s, surplus colors are universal in this common-neighbor
# graph. Removing them leaves exactly the s=4 graph above.
E = list(combinations(range(4),2))
diamonds = []
for m in range(1<<len(E)):
    g = graph(4,[e for i,e in enumerate(E) if m>>i&1])
    if 1 not in g[0] and common_clique_num(g,0,1)>=2:
        diamonds.append([len(z) for z in g])
print("degree sequences on endpoints + adjacent common neighbors:",diamonds)
assert diamonds == [[2,2,3,3]]

# Check path constructions using the actual missing-edge definition.
# a_k trees: center of degree 3 for even k, central edge for odd k.
def tree(k):
    if k%2:
        E,front,depth = [(0,1)],[0,1],(k-3)//2
        n = 2
    else:
        E,front,depth = [(0,1),(0,2),(0,3)],[1,2,3],(k-4)//2
        n = 4
    for _ in range(depth):
        new = []
        for u in front:
            for j in (n,n+1): E.append((u,j)); new.append(j)
            n += 2
        front = new
    return n,E

def haspath(g,k):
    def ext(i,used):
        return len(used)==k or any(ext(j,used|{j}) for j in g[i]-used)
    return any(ext(i,{i}) for i in range(len(g)))

def cert(n,k,E):
    g = graph(n,E)
    assert not haspath(g,k)
    good = 0
    for i,j in combinations(range(n),2):
        if j in g[i]: continue
        g[i].add(j); g[j].add(i)
        good += haspath(g,k)
        g[i].remove(j); g[j].remove(i)
    assert good == comb(n,2)-len(E)
    return n,k,n-len(E),good

tests = []
for k in (3,4):
    for n in range(k,9):
        E = [(i,i+1) for i in range(0,n-1,2)]
        if k==4 and n%2:
            E = [(0,1),(0,2),(1,2)]+[(i,i+1) for i in range(3,n,2)]
        tests.append(cert(n,k,E))
tests.append(cert(5,5,[(0,1),(0,2),(1,2),(3,4)]))
for n in (6,7,8,9):
    u = n if n<8 else n-2
    E = [(0,1),(0,2),(0,3)]+[(1,i) for i in range(4,u)]
    if u!=n: E.append((n-2,n-1))
    tests.append(cert(n,5,E))
for k in (6,7):
    n,E = tree(k)
    for m in (n,2*n-1,2*n):
        if m==2*n: EE = E+[(i+n,j+n) for i,j in E]
        else: EE = E+[(E[-1][0],j) for j in range(n,m)]
        tests.append(cert(m,k,EE))
print("path certificates (m,k,m-e,#good missing edges):", tests)
```
