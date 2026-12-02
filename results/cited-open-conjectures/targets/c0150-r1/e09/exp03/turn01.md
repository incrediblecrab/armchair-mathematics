```python
from itertools import permutations, product, combinations
from functools import cache
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb

P5 = ((0,1),(1,2),(2,3),(3,4))
F5 = ((0,1),(0,2),(0,3),(3,4))
S5 = ((0,1),(0,2),(0,3),(0,4))
P4 = ((0,1),(1,2),(2,3))
S4 = ((0,1),(0,2),(0,3))
caps = [(P4,0),(P4,1),(S4,0),(S4,1)]
cells = []
for name, E in [('P',P5),('F',F5),('S',S5)]:
    aut = [p for p in permutations(range(5))
           if {tuple(sorted((p[i],p[j]))) for i,j in E} == set(E)]
    for i,j in permutations(range(5),2):
        if (i,j) == min((p[i],p[j]) for p in aut):
            cells.append((name,E,i,j))
specs = list(product(range(len(cells)),range(4),range(4)))
def describe(h):
    c,a,b = specs[h]
    name,E,i,j = cells[c]
    return (name,i,j,a,b)
print("ordered cell orbits",Counter(c[0] for c in cells),
      "ordered capped descriptions",len(specs))

def tree(h,k):
    c,a,b = specs[h]
    _,E,i,j = cells[c]
    g = [[] for _ in range(5*k+8)]
    def edge(u,v):
        g[u].append(v)
        g[v].append(u)
    def place(es,d):
        for u,v in es: edge(d+u,d+v)
    place(caps[a][0],0)
    end = caps[a][1]
    for m in range(k):
        d = 4+5*m
        place(E,d)
        edge(end,d+i)
        end = d+j
    d = 4+5*k
    place(caps[b][0],d)
    edge(end,d+caps[b][1])
    return g

# Intern exact rooted AHU codes; equality of IDs is equality of rooted types.
children = []
ids = {}
def rooted(g,u,p=-1):
    key = tuple(sorted(rooted(g,v,u) for v in g[u] if v!=p))
    if key not in ids:
        ids[key] = len(children)
        children.append(key)
    return ids[key]

def unrooted(g):
    deg = [len(row) for row in g]
    leaves = [v for v,d in enumerate(deg) if d<=1]
    n = len(g)
    while n>2:
        n -= len(leaves)
        new = []
        for u in leaves:
            for v in g[u]:
                deg[v] -= 1
                if deg[v]==1: new.append(v)
        leaves = new
    return min(rooted(g,u) for u in leaves)

# Set t=H*x so component activities have integer coefficients through x^6.
H = 420
W = [None]
for s in range(1,8):
    # W_s = (-t)^(s-1) / ((1-(1-t)^s)/t).
    den = [(-1)**i * comb(s,i+1)*H**i for i in range(s)]
    assert all(v%s==0 for v in den)
    den = [v//s for v in den]
    w = [0]*7
    assert (-H)**(s-1)%s==0
    w[s-1] = (-H)**(s-1)//s
    for j in range(s,7):
        w[j] = -sum(den[i]*w[j-i] for i in range(1,min(j,s-1)+1))
    W.append(w)

def muladd(out,a,b):
    for i in range(min(len(out),len(a))):
        if a[i]:
            for j in range(min(len(b),len(out)-i)):
                out[i+j] += a[i]*b[j]

@cache
def series(u):
    # F[s] omits the activity of the open root component of size s.
    F = {1:[1,0,0,0,0,0,0]}
    for v in children[u]:
        G,Z = series(v)
        N = {}
        for s,f in F.items():
            if s not in N: N[s] = [0]*(8-s)
            muladd(N[s],f,Z)                     # joining edge omitted
            for r,g in G.items():
                if s+r<=7:
                    if s+r not in N: N[s+r] = [0]*(8-s-r)
                    muladd(N[s+r],f,g)           # joining edge retained
        F = N
    Z = [0]*7
    for s,f in F.items(): muladd(Z,f,W[s])
    assert Z[0]==1
    return F,Z

def logvec(h,k):
    Z = series(rooted(tree(h,k),0))[1]
    # y[j] = j*H^j [t^j]log R, by R'=R*(log R)'.
    y = [0]
    for j in range(1,7):
        y.append(j*Z[j]-sum(y[i]*Z[j-i] for i in range(1,j)))
    assert 2*y[1] == -(5*k+7)*H
    return tuple(y[1:])

L = [logvec(h,7) for h in range(len(specs))]
D = [tuple(b-a for a,b in zip(L[h],logvec(h,8))) for h in range(len(specs))]
assert all(tuple(a+2*d for a,d in zip(L[h],D[h])) == logvec(h,9)
           for h in range(len(specs)))
scales = [j*H**j for j in range(1,7)]
def rational(vec):
    return tuple(str(Fraction(v,s)) for v,s in zip(vec,scales))
print("sample",describe(0),"log at 7",rational(L[0]),"slope",rational(D[0]))

pairs = [(i,j) for i,j in combinations(range(len(specs)),2)
         if specs[i][0]!=specs[j][0]]
identity = []
isolated = defaultdict(list)
prefix_id = [0]*6
prefix_forced = [Counter() for _ in range(6)]
outside = Counter()
best = None
for i,j in pairs:
    root = None
    for m in range(6):
        d = L[i][m]-L[j][m]
        s = D[i][m]-D[j][m]
        if s:
            r = Fraction(7*s-d,s)
            if root is not None and r!=root: break
            root = r
        elif d: break
        if root is None:
            prefix_id[m] += 1
        elif root.denominator==1 and 7<=root<=20:
            k = int(root)
            prefix_forced[m][k] += 1
            if best is None or m+1>best[0]: best = (m+1,k,i,j)
    else:
        if root is None: identity.append((i,j))
        elif root.denominator==1 and 7<=root<=20:
            isolated[int(root)].append((i,j))
        else: outside[root] += 1
print("different-ordered-cell pairs",len(pairs))
print("prefix 1..6 identity counts",prefix_id)
print("prefix 1..6 forced integer k=7..20",
      [dict(sorted(c.items())) for c in prefix_forced])
print("six-equation identities",len(identity),"isolated outside interval",
      sorted((str(r),n) for r,n in outside.items()))

# Independent full stable-specialization evaluation. B(q^c) conditions the
# root color to be c; summing its z^j coefficient multiplies by 1/(1-q^j).
p = 998244353
def evaluator(q):
    inv = [0]+[pow((1-pow(q,j,p))%p,-1,p) for j in range(1,109)]
    @cache
    def ev(u):
        b = [0,1]
        for v in children[u]:
            a,S = ev(v)
            f = [S]+[(-x)%p for x in a[1:]]
            out = [0]*(len(b)+len(f)-1)
            for i,x in enumerate(b):
                if x:
                    for j,y in enumerate(f): out[i+j] += x*y
            b = [x%p for x in out]
        return b,sum(b[j]*inv[j] for j in range(1,len(b)))%p
    return lambda u: ev(u)[1]
ev3,ev243 = evaluator(3),evaluator(243)
print("k, unrooted types, distinct S(3), screened noniso cross-cell pairs,"
      " their Delta(3), unresolved after 243")
survivors = []
for k in range(3,21):
    codes = [unrooted(tree(h,k)) for h in range(len(specs))]
    reps = {c:h for h,c in enumerate(codes)}
    vals = {c:ev3(c) for c in reps}
    passing = pairs if k<7 else identity+isolated[k]
    check = {tuple(sorted((codes[i],codes[j]))) for i,j in passing
             if codes[i]!=codes[j]}
    delta = 1
    unresolved = []
    for a,b in check:
        d = vals[a]-vals[b]
        delta = delta*d*d%p
        if d==0 and ev243(a)==ev243(b):
            unresolved.append((describe(reps[a]),describe(reps[b])))
    print(k,len(reps),len(set(vals.values())),len(check),delta,len(unresolved))
    survivors.extend((k,u,v) for u,v in unresolved)
    if k==7 and check:
        for i,j in identity:
            if codes[i]!=codes[j]:
                print("identity near miss",describe(i),describe(j),
                      "S(3) at 7",vals[codes[i]],vals[codes[j]])
                break
    if best and k==best[1]:
        m,_,i,j = best
        diff = tuple(a-b for a,b in zip(L[i],L[j]))
        slope = tuple(a-b for a,b in zip(D[i],D[j]))
        print("deepest forced prefix",m,"at k",k,describe(i),describe(j),
              "difference at 7",rational(diff),"slope",rational(slope),
              "S(3)",vals[codes[i]],vals[codes[j]])
print("unresolved descriptions (cap IDs: P4 end, P4 inner, S4 center, S4 leaf)",
      survivors)
```
