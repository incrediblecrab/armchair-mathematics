```python
from math import comb, factorial, gcd
from fractions import Fraction
from functools import cache, lru_cache
from collections import Counter
from sympy import integer_nthroot

@lru_cache(maxsize=32768)
def factors(q, out):
    if out < 0 or out > q or (q-out) % 2:
        return 0, 0
    l = (q-out)//2
    # Return L(q,l) and (l/q)L(q,l); choose the short binomial index.
    b = comb(q-l-1, min(l-1, out)) if l else 0
    return comb(q-l, min(l, out)) + b, b

def transition(m, r, out):
    (X, U), (Y, V), (Z, W) = (
        factors(a+r, b) for a, b in zip(m, out)
    )
    v, rem = divmod(m[0]*U*Y*Z + m[1]*X*V*Z + m[2]*X*Y*W, r)
    assert rem == 0
    return v

@cache
def prefix(p, k):
    terms = []
    for h in range(k+1):
        m = (p+1-2*k, 2*h, 2*(k-h))
        c = transition((1,0,0), p, m)
        if c:
            terms.append((m,c))
    assert k*sum(c for m,c in terms) == comb(p-k,k-1)*comb(p+k-1,2*k-1)
    return terms

def by_grade(p, r, d, j):
    beta = r % 2
    D = d+beta
    out = (p+r+1-2*D, 2*j+beta, 2*(d-j)+beta)
    return [sum(c*transition(m,r,out) for m,c in prefix(p,k))
            for k in range(1,min(D,p//2)+1)]

# Independent check: construct every tree in preorder; the next vertex's
# parent is on the current rightmost path. Its preceding sibling, if any,
# is the next vertex on that path.
def enumerate_trees(p, r):
    A = Counter()
    lab, deg, depth, left = [0], [0], [0], [0,p,r]
    def visit(path):
        if not (left[1] or left[2]):
            ee = sum(v%2 == 0 and h%2 == 0 for v,h in zip(deg,depth))
            oe = sum(v%2 == 0 and h%2 == 1 for v,h in zip(deg,depth))
            A[ee//2,oe//2] += 1
            return
        for h, parent in enumerate(path):
            lower = lab[path[h+1]] if h+1 < len(path) else lab[parent]
            for a in range(max(1,lower),3):
                if not left[a]:
                    continue
                new = len(lab)
                left[a] -= 1
                deg[parent] += 1
                lab.append(a); deg.append(0); depth.append(h+1)
                visit(path[:h+1]+(new,))
                depth.pop(); deg.pop(); lab.pop()
                deg[parent] -= 1
                left[a] += 1
    visit((0,))
    return A

for p,r in ((4,5),(6,4)):
    A = enumerate_trees(p,r)
    n = (p+r)//2
    B = {(n-d,j): v for d in range(n+1) for j in range(d+1)
         if (v := sum(by_grade(p,r,d,j)))}
    assert A == B
    print("definition check:", (p,r), sum(A.values()), "trees")

@cache
def row(p, r, d):
    terms = by_grade(p,r,d,0)
    a0 = sum(terms)
    a1, a2 = (sum(by_grade(p,r,d,j)) for j in (1,2))
    g = (a0, a1-d*a0, a2-(d-2)*a1+d*(d-3)//2*a0)
    delta = g[1]**2-4*g[0]*g[2]
    if delta < 0:
        half = [a0,a1,a2]
        print("COUNTEREXAMPLE:", (p,r), "i =", (p+r)//2-d,
              "ascending row =", half+(half[::-1] if d==5 else half[-2::-1]),
              "gamma =", g, "discriminant =", delta)
        raise SystemExit
    assert min(g) > 0
    return g, delta, terms[0], terms[-1] if len(terms)==d+r%2 else 0

def block_size(p,s,D,beta,num,den,balanced):
    # lambda=(num/den)*((2D-1)!)^(-1/(D-1)) if balanced,
    # otherwise lambda=num/den. The floor is exact, even at a boundary.
    m = D-1
    rad = (num*p**s)**m // ((2*den)**m *
                              (factorial(2*D-1) if balanced else 1))
    return 2*int(integer_nthroot(rad,m)[0])+beta

P = list(range(2,98,2))+[128,256,512,1024,4096,65536,10**6]
scales = [(1,4,True),(1,2,True),(1,1,True),(2,1,True),(4,1,True),
          (1,1,False)]
best, largest, tested, equalities = {}, {}, set(), set()
for d in (4,5):
    for beta in (0,1):
        D = d+beta
        for s in (1,3,4):
            group = d,beta,s
            for p in P:
                for num,den,balanced in scales:
                    r = block_size(p,s,D,beta,num,den,balanced)
                    if r < 1 or (p+r)//2 < d:
                        continue
                    key = p,r,d
                    g,delta,first,last = row(*key)
                    tested.add(key)
                    if delta == 0:
                        equalities.add(key)
                    ratio = Fraction(g[1]**2,4*g[0]*g[2])
                    if group not in best or ratio < best[group][0]:
                        best[group] = ratio,p,r
                    if p == P[-1] and (num,den,balanced)==(1,1,True):
                        largest[group] = ratio,Fraction(first,last)

def floor_scaled(x, scale=10**9):
    return x.numerator*scale//x.denominator

print("unique rows:", len(tested), "negative discriminants: 0",
      "zero discriminants:", len(equalities))
print("d beta s | floor(10^9 * minimum margin), attaining (p,r)",
      "| at p=10^6, balanced lambda: floor(10^9 * margin),",
      "exact decade of grade-1/grade-D constant-term ratio")
for key, (margin,p,r) in sorted(best.items()):
    big, mix = largest[key]
    decade = len(str(mix.numerator))-len(str(mix.denominator))
    if mix < Fraction(10)**decade:
        decade -= 1
    print(*key, "|", floor_scaled(margin), (p,r), "|", floor_scaled(big),
          decade, "mix per billion:", floor_scaled(mix) if key[-1]==3 else "-")

p,d,beta,s = 12,5,1,3
r = block_size(p,s,d+beta,beta,1,1,True)
g,delta,first,last = row(p,r,d)
c = gcd(*g)
print("finite balanced example:", (p,r), "i =", (p+r)//2-d,
      "gamma content =", c, "primitive gamma =", tuple(v//c for v in g),
      "primitive discriminant =", delta//c**2,
      "grade 1 / grade D in constant term =", Fraction(first,last))
```
