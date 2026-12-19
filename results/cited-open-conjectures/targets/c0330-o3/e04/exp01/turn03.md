```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from math import comb, gcd
import sympy as sp

d,f,h,b = sp.symbols("d f h b")
X = sp.symbols("x:3")
def B(j):
    return j*(j-1)//2

# Exact Fourier-Motzkin elimination on expressions constrained to be >= 0.
# Infeasibility over Q certifies infeasibility over Z, without a cutoff on d.
def feasible(exprs, vs):
    rows = set()
    for e in exprs:
        c = sp.expand(sp.sympify(e)).as_coefficients_dict()
        rows.add(tuple(int(c.get(z, 0)) for z in vs) +
                 (int(c.get(sp.Integer(1), 0)),))
    while rows:
        clean = set()
        for row in rows:
            if not any(row[:-1]):
                if row[-1] < 0:
                    return False
                continue
            g = reduce(gcd, row, 0)
            clean.add(tuple(a//g for a in row))
        if not clean:
            return True
        n = len(next(iter(clean)))-1
        i = min(range(n), key=lambda j:
                sum(r[j]>0 for r in clean)*sum(r[j]<0 for r in clean))
        pos = [r for r in clean if r[i]>0]
        neg = [r for r in clean if r[i]<0]
        drop = lambda r: r[:i]+r[i+1:]
        rows = {drop(r) for r in clean if not r[i]}
        for u in pos:
            for v in neg:
                rows.add(drop(tuple(u[i]*z-v[i]*y for y,z in zip(u,v))))
    return True

assert not feasible([d-h, h-d-1], (d,h))
assert feasible([d-h, h-d, 2*d-1, 1-2*d], (d,h))
survivors, tried = [], Counter()
for t in (2,3):
    for L in range(t+1):
        pmax = t-1
        while B(pmax+1-t) <= t+L*L-B(t)-1:
            pmax += 1
        for ps in combinations_with_replacement(range(pmax+1),t-L):
            P = sum(ps)
            if L == 0 and P < 4:
                continue
            qmax = B(t) if L == t else (P+2*L*L-t*(t-1))//2
            for q in range(1,qmax+1):
                tried[t,L] += 1
                xs = X[:len(ps)]
                vs = (d,f,h,b,*xs)
                R = (t-1)*d+B(t)+q
                eq = [d-(7 if q==1 else t+2), f,h,b, *xs,
                      f+h-b-R, 2*b-h, P+L*L-f,
                      L*d+sum(xs)-h, h-sum(xs)]
                if L == t:
                    eq.append(t*(t-1)-f)
                for p,x in zip(ps,xs):
                    eq += [d-p-x, f-p]
                    if p >= t:
                        r = p+1-t
                        eq.append(b-B(r)-r*x)
                if not feasible(eq,vs):
                    continue
                survivors.append((t,L,q,ps))
                if L == 0:
                    ids = [f-4,h-2*b,b-d+2,*[x-b for x in xs]]
                elif L == 1:
                    ids = [f-3,h-2*d+2,b-d+1,xs[0]-d+2]
                else:
                    ids = [f-2,h-2*d,b-d]
                for z in ids:
                    assert not feasible(eq+[z-1],vs)
                    assert not feasible(eq+[-z-1],vs)
                if L == 0:
                    assert not feasible(eq+[d-sum(xs)],vs)
print("degree/deficit tuples tested:", dict(tried))
print("all surviving (t,L,q,mandatory degrees):",survivors)
assert survivors == [(2,0,1,(2,2)),(2,1,1,(2,)),(2,2,1,())]

def graph(n,edges):
    g = [set() for _ in range(n)]
    for i,j in edges:
        g[i].add(j)
        g[j].add(i)
    return g

def common_clique_num(g,i,j):
    Z = g[i]&g[j]
    return max(len(S) for k in range(len(Z)+1) for S in combinations(Z,k)
               if all(v in g[u] for u,v in combinations(S,2)))

# The only common neighbors of two differently colored leaves in the t=1
# star can be in W or at the center. For s>4, extra colors just add a clique
# of universal vertices to this common-neighbor graph.
s = 4
W = range(s+1)
a,c,u = s+1,s+2,s+3
g = graph(s+4,list(combinations(W,2))+[(a,c),(u,c)]+
          [(i,j) for i,col in [(a,0),(u,1),(c,2)] for j in W if j!=col])
print("t=1 star common clique number, required:",common_clique_num(g,a,u),s)
assert common_clique_num(g,a,u)==s-1

# t=2,L=2: disjoint masks on two nonadjacent rows need two adjacent
# common row neighbors. Check all possible induced graphs on those four.
E = list(combinations(range(4),2))
diamonds = []
for m in range(1<<len(E)):
    g = graph(4,[e for i,e in enumerate(E) if m>>i&1])
    if 1 not in g[0] and common_clique_num(g,0,1)>=2:
        diamonds.append([len(z) for z in g])
print("degrees in every four-row obstruction:",diamonds)
assert diamonds == [[2,2,3,3]]

def haspath(g,k):
    def ext(i,used):
        return len(used)==k or any(ext(j,used|{j}) for j in g[i]-used)
    return any(ext(i,{i}) for i in range(len(g)))

def cert(n,k,E):
    g = graph(n,E)
    assert not haspath(g,k)
    good = 0
    for i,j in combinations(range(n),2):
        if j in g[i]:
            continue
        g[i].add(j)
        g[j].add(i)
        good += haspath(g,k)
        g[i].remove(j)
        g[j].remove(i)
    assert good == comb(n,2)-len(E)
    return n,k,n-len(E),good

def threshold_tree(k):
    if k%2:
        E,front,depth,n = [(0,1)],[0,1],(k-3)//2,2
    else:
        E,front,depth,n = [(0,1),(0,2),(0,3)],[1,2,3],(k-4)//2,4
    for _ in range(depth):
        new = []
        for u in front:
            for j in (n,n+1):
                E.append((u,j))
                new.append(j)
            n += 2
        front = new
    return n,E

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
    if u!=n:
        E.append((n-2,n-1))
    tests.append(cert(n,5,E))
for k in (6,7):
    n,E = threshold_tree(k)
    for m in (n,2*n-1,2*n):
        if m==2*n:
            EE = E+[(i+n,j+n) for i,j in E]
        else:
            EE = E+[(E[-1][0],j) for j in range(n,m)]
        tests.append(cert(m,k,EE))
print("path certificates (m,k,m-e,#good missing edges):", tests)
```
