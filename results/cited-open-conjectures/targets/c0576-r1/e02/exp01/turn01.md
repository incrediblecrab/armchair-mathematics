```python
from itertools import combinations
from math import comb
import networkx as nx

def mask(s):
    return sum(1 << i for i in s)

E = range(8)
pairs = [mask((i, i+4)) for i in range(4)]
X = pairs[0] | pairs[2]
quads = [x | y for x, y in combinations(pairs, 2) if x | y != X]
H = quads + [mask(t) for t in combinations(E, 3)
             if not any(mask(t) & Q == mask(t) for Q in quads)]
L = [mask(t) for t in combinations(E, 2)]
caps = [max(sum(h & l == l for h in H) for l in L),
        max(sum(bool(h & (1 << p)) for h in H) for p in E), len(H)]
print("Hyperplanes by size:", {s:sum(h.bit_count()==s for h in H) for s in (3,4)},
      "maximum line, point, global incidence:", caps)

# For a row let n_t count its hyperplanes of height t>=3. For each
# nonnegative integral weight vector u the next row must satisfy
# sum_t t*u_t*n_t <= a*max_previous_row sum_t u_t*n_t.
# This follows by summing the interval witness inequalities, first
# on [p,E], then on [empty,E]. Round only by enumerating integral rows.
def outer(a,m):
    T = [t for t in range(3,m+1) if t==m or t+m<=a+1]
    d = len(T)
    rowcap = [1 if 2*t>a+1 else len(H) for t in T]
    def enum(con, cap):
        con = [(u,b) for u,b in con if any(u)] + [([1]*d,cap)]
        out = []
        def rec(i,left,row):
            if i==d:
                out.append(tuple(row))
                return
            mx = min([rowcap[i]]+[v//u[i] for (u,_),v in zip(con,left) if u[i]])
            for n in range(mx+1):
                rec(i+1,[v-n*u[i] for (u,_),v in zip(con,left)],row+[n])
        rec(0,[b for _,b in con],[])
        return out
    R = enum([([t-1 for t in T],a-1)],caps[0])
    U = {tuple(int(j==i) for j in range(d)) for i in range(d)}
    for lo in range(d):
        for hi in range(lo+1,d+1):
            for f in (lambda t:1, lambda t:t-1, lambda t:t, lambda t:t*t,
                      lambda t:comb(t,3), lambda t:(t-1)*(t-2)):
                U.add(tuple(f(t) if lo<=i<hi else 0 for i,t in enumerate(T)))
    for cap in caps[1:]:
        con = []
        for u in U:
            bound = a*max(sum(x*y for x,y in zip(r,u)) for r in R)
            con.append(([t*x for t,x in zip(T,u)],bound))
        R = enum(con,cap)
    return [tuple((t,n) for t,n in zip(T,r) if n) for r in R
            if r[-1] and sum(r)>=2 and sum(n*comb(t,3) for n,t in zip(r,T))>comb(a-1,3)]

for a in range(4,13):
    surviving = [r for m in range(3,a) for r in outer(a,m)]
    print("a =",a,"unexcluded tall-height multisets:",len(surviving),
          "first six:",surviving[:6],flush=True)

# At a=5, tall heights must all be 3 and every two tall hyperplanes
# must meet in a line. No line can belong to three such hyperplanes.
G = nx.Graph()
G.add_nodes_from(H)
G.add_edges_from((h,g) for h,g in combinations(H,2) if (h&g).bit_count()==2)
valid = {}
for C in nx.enumerate_all_cliques(G):
    if all(sum(h&l==l for h in C)<=2 for l in L):
        valid[len(C)] = valid.get(len(C),0)+1
print("a=5: exact intersecting supports surviving line capacities, by size:",valid)
```
