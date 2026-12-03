```python
from itertools import combinations, product
from collections import defaultdict, Counter
from functools import reduce
import sympy as sp

I = range(4)
edges = [(i,j) for i in I for j in I if i != j]
bit = {(i,j): 1 << (4*i+j) for i,j in edges}
full = sum(bit.values())
pairs = [list(combinations([i for i in I if i != k], 2)) for k in I]

def matching(E):
    return len({i for i,j in E}) == len(E) == len({j for i,j in E})

options = []
for k in I:
    allowed = [e for e in edges if k not in e]
    opts = []
    for n in range(4):
        for E in combinations(allowed,n):
            if matching(E):
                row = tuple(int((i,j) in E) + int((j,i) in E) for i,j in pairs[k])
                opts.append((sum(bit[e] for e in E),row))
    options.append(opts)
assert [len(o) for o in options] == [18]*4

raw = defaultdict(list)
for t in product(*options):
    m = tuple(a for a,r in t)
    if (m[0]|m[1]|m[2]|m[3]).bit_count() == sum(a.bit_count() for a in m):
        raw[tuple(r for a,r in t)].append(m)
live = set(raw)
def sizes():
    return sum(len(raw[s]) for s in live), len(live)
print("disjoint labeled matching tuples, distinct quadratic systems:", sizes(), flush=True)

def form(k,row,a):
    return a[k]**2 + sum(n*a[i]*a[j] for n,(i,j) in zip(row,pairs[k]))

rows = [sorted({r for m,r in opts}) for opts in options]
for ell in (2,3,5,7,11):
    vectors = [(a,b,c,(-a-b-c)%ell) for a,b,c in product(range(ell),repeat=3)
               if (a,b,c) != (0,0,0)]
    good = {(k,r): sum(1<<j for j,a in enumerate(vectors)
                        if (form(k,r,a)-a[k])%ell == 0)
            for k in I for r in rows[k]}
    live = {s for s in live if good[0,s[0]] & good[1,s[1]] & good[2,s[2]] & good[3,s[3]]}
    print("after prime",ell,sizes(),flush=True)

# A negative output must receive a negative off-diagonal product.
live = {s for s in live if all(any(n and (i<2)!=(j<2)
                                    for n,(i,j) in zip(s[k],pairs[k])) for k in (2,3))}
print("after necessary sign test:", sizes(), flush=True)

def rename(s,pi):
    t = [[0]*3 for _ in I]
    for k in I:
        for n,(i,j) in zip(s[k],pairs[k]):
            d = tuple(sorted((pi[i],pi[j])))
            t[pi[k]][pairs[pi[k]].index(d)] = n
    return tuple(map(tuple,t))

perms = [(i,1-i,j,5-j) for i in (0,1) for j in (2,3)]
reps = sorted({min(rename(s,pi) for pi in perms) for s in live})
assert all(s in live for s in reps)
print("systems up to sign-preserving relabeling:",len(reps),flush=True)

x,y = sp.symbols("x y")  # x=q/p, y=r/p
v = (sp.Integer(1),x,-y,y-1-x)
def poly(e):
    return sp.Poly(e,x,y,domain=sp.QQ)
Q = {(k,r):poly(form(k,r,v)) for k in I for r in rows[k]}
V = list(map(poly,v))
def pgcd(fs):
    return reduce(lambda a,b:a.gcd(b),fs).monic()

curves = defaultdict(list)
ints = defaultdict(set)
positive_scales = Counter()
for s in reps:
    A = Q[0,s[0]]
    F = [Q[k,s[k]]-V[k]*A for k in (1,2,3)]
    F = [f for f in F if not f.is_zero]
    assert F
    D = pgcd(F)
    if D.total_degree():
        forbidden = V[1]*V[2]*V[3]*A
        for h,mult in D.factor_list()[1]:
            if not forbidden.rem(h).is_zero:
                curves[str(h.monic().as_expr())].append(s)
    R = [f.exquo(D) for f in F]
    if any(f.total_degree()==0 for f in R):
        continue
    G = sp.groebner([f.as_expr() for f in R],x,y,order="lex",domain=sp.QQ)
    elim = [f for f in G.polys if f.degree(x)==0]
    assert elim
    for yy in sp.Poly(elim[0].as_expr(),y,domain=sp.QQ).ground_roots():
        if yy <= 0:
            continue
        Rx = [sp.Poly(f.as_expr().subs(y,yy),x,domain=sp.QQ) for f in R]
        for xx in pgcd([f for f in Rx if not f.is_zero]).ground_roots():
            if xx <= 0 or 1+xx <= yy:
                continue
            sub = {x:xx,y:yy}
            scale_inverse = A.as_expr().subs(sub)
            if scale_inverse <= 0:
                continue
            a = tuple(z.subs(sub)/scale_inverse for z in v)
            assert sum(a)==0 and all(form(k,s[k],a)==a[k] for k in I)
            positive_scales["rational system-vector pairs"] += 1
            if all(z.is_Integer for z in a):
                ints[tuple(map(int,a))].add(s)

print("residual zero-dimensional systems:",dict(positive_scales),flush=True)
print("common curve factors not contained in a forbidden locus (factor, system count, first system):",
      [(h,len(ss),ss[0]) for h,ss in sorted(curves.items())],flush=True)
print("integral weights and representative system counts:",
      [(a,len(ss)) for a,ss in sorted(ints.items())],flush=True)

allmatch = [(sum(bit[e] for e in E),E) for n in range(1,5)
            for E in combinations(edges,n) if matching(E)]
for a,systems in sorted(ints.items()):
    zero = [m for m,E in allmatch if sum(a[i]*a[j] for i,j in E)==0]
    def parts(left):
        if not left:
            yield ()
        else:
            pivot = left & -left
            for m in zero:
                if m & pivot and m & left == m:
                    for tail in parts(left^m):
                        yield (m,)+tail
    count = Counter()
    example = None
    for s in systems:
        for m in raw[s]:
            found = False
            for out in parts(full ^ (m[0]|m[1]|m[2]|m[3])):
                found = True
                T = [[i if i==j else next(k for k,b in enumerate(m+out) if b&bit[i,j])
                      for j in I] for i in I]
                coeff = [0]*(4+len(out))
                for i,j in product(I,repeat=2):
                    coeff[T[i][j]] += a[i]*a[j]
                assert coeff == list(a)+[0]*len(out)
                count["partitions"] += 1
                if example is None:
                    example = T
            count["supported matching tuples"] += 1
            count["tuples with partition"] += int(found)
    print("outside test (representative systems only):",a,dict(count),
          "first partial table:",example,flush=True)
```
