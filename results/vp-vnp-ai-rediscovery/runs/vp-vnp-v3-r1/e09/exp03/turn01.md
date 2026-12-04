```python
from collections import Counter, defaultdict
from itertools import product
import sympy as sp

# R(a,b,c) means exactly one literal is true. Check a unique-extension AND
# compiler (z is the output), including every combination of input signs.
def R(*xs):
    return sum(xs) == 1

for x,y in product(range(2), repeat=2):
    ext = [(z,a,b,c) for z,a,b,c in product(range(2), repeat=4)
           if R(c,z,1-x) and R(b,z,1-y) and R(a,b,x)]
    assert len(ext) == 1 and ext[0][0] == x*y
assert [(t,a,b,c) for t,a,b,c in product(range(2), repeat=4)
        if R(t,a,b) and R(t,b,c) and R(t,a,c)] == [(1,0,0,0)]

# Actual colored matching compiler. Two rows per occurrence (a false and
# a true token); cycle columns first, clause columns second. The unused
# token's label is the occurrence's truth value. An anchor edge carries
# the tag for the chosen bit, recorded here by a (variable,bit) pair.
def pencil(clauses):
    L = 3*len(clauses)
    occ = defaultdict(list)
    for k,(v,pos) in enumerate(lit for cl in clauses for lit in cl):
        occ[v].append((k,pos))
    colors = [[] for _ in range(2*L)]
    for v,ks in occ.items():
        assert len(ks) >= 2
        for h,(k,pos) in enumerate(ks):
            for bit in (0,1):
                truth = bit if pos else 1-bit
                colors[k].append((2*k+1-truth, ks[(h+bit)%len(ks)][0],
                                  ((v,bit),) if h==0 else ()))
    for j in range(len(clauses)):
        k = 3*j
        for slot,choices in enumerate([[(0,1),(1,1),(2,1)],
                                        [(0,0),(2,0)],[(1,0),(2,0)]]):
            col = L+k+slot
            colors[col] = [(2*(k+h)+t,col,()) for h,t in choices]
    return colors

def matching_tags(colors):
    ans = Counter()
    def dfs(k, rows, cols, tags):
        if k == len(colors):
            ans[tuple(sorted(tags))] += 1
            return
        for i,j,tag in colors[k]:
            if (rows>>i)&1 or (cols>>j)&1:
                continue
            dfs(k+1,rows|1<<i,cols|1<<j,tags+tag)
    dfs(0,0,0,())
    return ans

def check(clauses):
    n = 1+max(v for cl in clauses for v,_ in cl)
    truth = Counter({tuple(enumerate(x)):1 for x in product(range(2),repeat=n)
                     if all(R(*(x[v] if pos else 1-x[v] for v,pos in cl))
                            for cl in clauses)})
    ans = matching_tags(pencil(clauses))
    assert ans == truth, (clauses,ans,truth)
    return sum(ans.values())

count = models = 0
for signs in product(range(2), repeat=6):
    formula = [list(zip(vs,ps)) for vs,ps in
               [((0,1,2),signs[:3]),((2,0,1),signs[3:])]]
    models += check(formula)
    count += 1
print("Unique-extension gate and output gadgets passed.")
print("Two-clause signed instances:",count,"tagged monomials:",models,
      "(matched with integer multiplicity, not just parity).")

ts = sp.symbols("t:3")
X = sp.Matrix(3,3,sp.symbols("x:9"))
I = sp.eye(3)
E = sp.zeros(3)
E[0,1] = 1
expr = (ts[0]*I + ts[1]*(I+E) + ts[2]*X).det()
D = sp.Poly(expr,*ts).coeff_monomial(ts)
assert sp.Poly(D-X[1,0],*list(X),modulus=2).is_zero
print("D(I,I+E12,X) over the integers:",D,"; modulo 2:",X[1,0])
```
