```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def lattice(n):
    M = 1 << n
    lo = [sum(1 << x for x in range(M) if x & q == x) for q in range(M)]
    hi = [sum(1 << x for x in range(M) if x & q == q) for q in range(M)]
    cells = [[sum(1 << x for x in range(M) if x & q == t)
              for t in range(M) if t & q == t] for q in range(M)]
    return lo, hi, cells

# Charge the continuation loss at U according to the longest chains of P
# strictly below and strictly above U. Only positive lengths are charged.
types = list(product((1,2), range(1,4), range(1,4)))
idx = {v:i for i,v in enumerate(types)}
rows = {}
def bound(row, rhs):
    k = tuple(row)
    rows[k] = min(rows.get(k,rhs),rhs)

for s,l,r in types:
    for L,R in ((l+1,r),(l,r+1)):
        if (s,L,R) in idx:
            row = [0]*18
            row[idx[s,l,r]], row[idx[s,L,R]] = 1,-1
            bound(row,0)

lo,hi,cells = lattice(4)
for P in range(1,1<<16):
    U = [u for u in range(16) if P>>u&1]
    h = [0]*5
    for q,c in enumerate(cells):
        if all(z&P for z in c): h[q.bit_count()] += 1
    losses = [6*(len(U)-sum(h[:4])), 6*(len(U)-h[0]-h[1])-5*h[2]]
    if max(losses)<=0: continue
    L,R = {},{}
    for u in U:
        L[u] = max((1+L[v] for v in U if v!=u and v&u==v),default=0)
    for u in reversed(U):
        R[u] = max((1+R[v] for v in U if v!=u and v&u==u),default=0)
    for s,loss in enumerate(losses,1):
        if loss<=0: continue
        row = [0]*18
        for u in U:
            if L[u] and R[u]: row[idx[s,L[u],R[u]]] -= 6
        bound(row,-loss)
print("distinct outside and monotonicity inequalities", len(rows))

lo,hi,cells = lattice(5)
inside = []
def visit(A,free,lower_ideal,upper_ideal):
    h = [0]*3
    row = [0]*18
    for q,c in enumerate(cells):
        s = q.bit_count()
        if s>2 or not all(z&A for z in c): continue
        h[s] += 1
        if not s: continue
        # Each strict predecessor in a chain needs a DIFFERENT member
        # in each trace cell, not contained in any current member.
        l = min(3,min((z & ~lower_ideal).bit_count() for z in c))
        r = min(3,min((z & ~upper_ideal).bit_count() for z in c))
        if l and r: row[idx[s,l,r]] += (8 if s==1 else 5)
    slack = 10*(h[0]-A.bit_count())+8*h[1]+5*h[2]
    inside.append((A,tuple(row),slack))
    bound(row,slack)
    while free:
        z = free & -free; free ^= z
        a = z.bit_length()-1
        visit(A|z,free&~(lo[a]|hi[a]),lower_ideal|lo[a],upper_ideal|hi[a])
visit(0,(1<<32)-1,0,0)
assert len(inside)==7581
naive = [F(1,6) if s==1 and min(l,r)>=2 else F(2,3) if s==2 else F(0)
         for s,l,r in types]
bad = [(A,slack-sum(v*c for v,c in zip(row,naive)))
       for A,row,slack in inside if sum(v*c for v,c in zip(row,naive))>slack]
print("refined elementary charge failures",len(bad),"examples",bad[:20])
mat = np.array(list(rows),dtype=int)
rhs = np.array(list(rows.values()),dtype=int)
p = linprog(np.ones(18),A_ub=mat,b_ub=rhs,bounds=(0,None),method="highs")
print("combined inequalities",len(rows),"LP status",p.message)
if p.success:
    sol = [F(float(x)).limit_denominator(10**6) for x in p.x]
    assert all(x>=0 for x in sol)
    assert all(sum(x*y for x,y in zip(row,sol))<=b for row,b in rows.items())
    print("EXACT charge certificate",[(k,str(x)) for k,x in zip(types,sol)])
else:
    # Locate costly inside fibers, allowing a single common additive slack.
    ext = np.vstack([np.r_[row,-int(any(x>0 for x in row) and all(x>=0 for x in row))]
                     for row in mat])
    p = linprog([0]*18+[1],A_ub=ext,b_ub=rhs,bounds=(0,None),method="highs")
    if p.success:
        sol = [F(float(x)).limit_denominator(10000) for x in p.x[:18]]
        print("relaxed charges",list(map(str,sol)),"relaxation",p.x[-1])
        fail = Counter()
        for A,row,slack in inside:
            excess = sum(v*c for v,c in zip(row,sol))-slack
            if excess>0:
                ranks = tuple(sum(1 for x in range(32) if A>>x&1 and x.bit_count()==j)
                              for j in range(6))
                fail[(ranks,str(excess))]+=1
        print("residual failures by rank profile and excess in tenths",fail)
```
