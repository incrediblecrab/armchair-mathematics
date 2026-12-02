```python
from itertools import combinations_with_replacement
from math import comb, prod

# Flag counts in the basis (1,e1(n),...,e5(n),R).
def lower_flags(s, ranks):
    f = 1
    for j in reversed(ranks):
        f *= comb(s, j)
        s = j
    return f

def flags(ranks):
    v = [0]*7
    if not ranks:
        v[0] = 1
        return v
    j = ranks[-1]
    v[j] = lower_flags(j, ranks[:-1])
    if j == 5:
        v[6] = lower_flags(6, ranks[:-1]) - 6*v[5]
    # Split just before the first infinity flat. Its support has size rank-1.
    for h in range(len(ranks)):
        aff, inf = ranks[:h], [r-1 for r in ranks[h:]]
        j = aff[-1] if aff else 0
        if inf[0] < max(1, j):
            continue
        w = lower_flags(j, aff[:-1]) * comb(6-j, inf[0]-j)
        for k, l in zip(inf, inf[1:]):
            w *= comb(6-k, l-k)
        v[j] += w
    return v

alpha = [flags([r for r in range(1,6) if m & (1<<(r-1))]) for m in range(32)]
beta = [v[:] for v in alpha]
for j in range(5):
    for m in range(32):
        if m & (1<<j):
            beta[m] = [a-b for a,b in zip(beta[m],beta[m^(1<<j)])]
G = [[0]*7 for _ in range(3)]
for s in range(16):
    if not (s & (s<<1)):
        k = s.bit_count()
        G[k] = [a+b for a,b in zip(G[k], beta[31^s])]
print("gamma rows, basis (1,e1,e2,e3,e4,e5,R):", G)

def elementary(n):
    v = [1]+[0]*5
    for a in n:
        for i in range(5,0,-1):
            v[i] += a*v[i-1]
    return v

def overlap(n):
    # Coefficient at k corresponds to b = k+5-n6, reversing the sixth level.
    v = [1]
    for a in n:
        w = []
        acc = 0
        for k in range(len(v)+a-1):
            acc += (v[k] if k<len(v) else 0) - (v[k-a] if k>=a else 0)
            w.append(acc)
        v = w
    return v

def compute(base, R):
    A,B,C = (c+row[6]*R for c,row in zip(base,G))
    return A,B,C,B*B-4*A*C

smallest = None
families = cases = bad = 0
for n in combinations_with_replacement(range(2,15),6):
    e = elementary(n)
    base = [sum(a*b for a,b in zip(row,e)) for row in G]
    ov = overlap(n)
    assert sum(ov) == prod(n)
    families += 1
    for k,R in enumerate([0]+ov):
        b = k+4-n[-1]
        A,B,C,D = compute(base,R)
        cases += 1
        if D<0:
            bad += 1
            if bad == 1:
                print("COUNTEREXAMPLE n,b,R,gamma,D:",n,b,R,(A,B,C),D)
        if smallest is None or D<smallest[0]:
            smallest = (D,n,b,R,(A,B,C))
    if n==(2,)*6:
        print("all widths 2: R sequence",ov,"central case",compute(base,max(ov)))
print("families, shift cases incl. one disjoint shift, failures, minimum D:",families,cases,bad,smallest)

# Look for a single negative argument -1/d at which every gamma polynomial
# is negative. Check both R endpoints since the evaluation is affine in R.
# R <= min_i prod_{j!=i} n_j <= e5/6.
for d in range(1,101):
    L = [d*d*a-d*b+c for a,b,c in zip(*G)]
    ends = []
    for end in (0,1):
        q = [6*c for c in L[:6]]
        q[5] += end*L[6]
        # Expand in elementary symmetric functions of y_i=n_i-2.
        ends.append([sum(q[k]*comb(6-j,k-j)*2**(k-j) for k in range(j,6)) for j in range(6)])
    if all(v[0]<0 and max(v)<=0 for v in ends):
        print("universal separator d, coefficients of 6*d^2*gamma(-1/d) at R=0,e5/6:",d,ends)
        break
else:
    print("no integer separator certified by this endpoint bound")
```
