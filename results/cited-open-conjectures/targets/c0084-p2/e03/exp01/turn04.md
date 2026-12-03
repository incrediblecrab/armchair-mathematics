```python
import ctypes as C
from ctypes.util import find_library
from functools import lru_cache
from itertools import permutations, combinations, product
from time import monotonic

# Standalone second computation; no files from earlier runs are needed.
lib = C.CDLL(find_library("isl"))
P = C.c_void_p
def bind(name, result, *args):
    f = getattr(lib, "isl_" + name)
    f.restype, f.argtypes = result, args
    return f

ctx = bind("ctx_alloc", P)()
read = bind("map_read_from_str", P, P, C.c_char_p)
copy = bind("map_copy", P, P)
free = bind("map_free", P, P)
union = bind("map_union", P, P, P)
inter = bind("map_intersect", P, P, P)
subtract = bind("map_subtract", P, P, P)
compose = bind("map_apply_range", P, P, P)
coalesce = bind("map_coalesce", P, P)
isempty = bind("map_is_empty", C.c_int, P)
isequal = bind("map_is_equal", C.c_int, P, P)
sample = bind("map_sample", P, P)
bstr = bind("basic_map_to_str", P, P)
bfree = bind("basic_map_free", P, P)
errmsg = bind("ctx_last_error_msg", C.c_char_p, P)
cfree = C.CDLL(None).free
cfree.argtypes, cfree.restype = [P], None

def truth(v):
    if v < 0:
        raise RuntimeError(errmsg(ctx))
    return bool(v)

class Map:
    def __init__(self, p):
        if not p:
            raise RuntimeError(errmsg(ctx))
        self.p = p
    def __del__(self):
        if hasattr(self, "p"):
            free(self.p)
    def op(self, fun, other):
        return Map(fun(copy(self.p), copy(other.p)))
    def __and__(self, other): return self.op(inter, other)
    def __or__(self, other): return self.op(union, other)
    def __sub__(self, other): return self.op(subtract, other)
    def then(self, other): return self.op(compose, other)
    def compact(self): return Map(coalesce(copy(self.p)))
    def empty(self): return truth(isempty(self.p))
    def equals(self, other): return truth(isequal(self.p, other.p))
    def point(self):
        bm = sample(copy(self.p))
        t = bstr(bm)
        result = C.string_at(t).decode()
        cfree(t)
        bfree(bm)
        return result

def mk(clauses):
    return Map(read(ctx, ("{ [p,q] -> [a,b] : " + " and ".join(clauses) + " }").encode()))

class F(tuple):
    def __add__(self, b):
        if isinstance(b, int):
            return F((*self[:4], self[4]+b))
        return F(x+y for x,y in zip(self,b))
    __radd__ = __add__
    def __neg__(self): return F(-x for x in self)
    def __sub__(self,b): return self+(-b)
    def __mul__(self,n): return F(x*n for x in self)
    __rmul__ = __mul__
    def text(self):
        items = [("+" if n>0 else "-") + (str(abs(n))+"*" if abs(n)!=1 else "") + v
                 for n,v in zip(self,"pqab") if n]
        if self[4] or not items: items.append("%+d" % self[4])
        return "".join(items).lstrip("+")

p,q,a,b = [F(int(i==j) for i in range(5)) for j in range(4)]
G,H = (p,q,-p-q),(a,b,-a-b)
R = list(permutations((1,2,3)))
pairs = list(combinations(range(3),2))
def win(g,r): return tuple(3*h+t for h,t in zip(g,r))
def ds(u): return (u[2]-u[0]-3,u[0]-u[1],u[1]-u[2])
def ge(f): return f.text()+" >= 0"
def eq(f): return f.text()+" = 0"
def OR(cs): return "("+" or ".join(cs)+")"
def AND(cs): return "("+" and ".join(cs)+")"

universe = mk(["0 = 0"])
nothing = mk(["0 = 1"])
clock = monotonic()

# Greater -> lesser, directly from the three prefixes of the rank criterion.
# For fixed threshold residue the three heights have fixed sum, so domination
# of their maximum and reverse domination of their minimum are equivalent to
# all rank inequalities. Testing all three residues compares raw extrema.
order = {}
for r,s in product(R,repeat=2):
    W,X = win(G,r),win(H,s)
    violations = []
    for end in range(3):
        V = [w-3*int(j>end) for j,w in enumerate(W)]
        for i,x in enumerate(X):
            v = x-3*int(i>end)
            for sign in (-1,1):
                violations.append(AND(ge(sign*(v-w)-1) for w in V))
    order[r,s] = (universe-mk([OR(violations)])).compact()
print("Built 36 unbounded prefix-rank order relations.",flush=True)

@lru_cache(None)
def eligible(x,i,j,mask):
    y = list(x)
    y[i],y[j] = y[j],y[i]
    y = tuple(y)
    Y,X = win(G,y),win(H,x)
    c = 3-i-j
    # Swapped residues and one unchanged coordinate force exactly a right
    # reflection. Its direction is tested by rank, not by a sign shortcut.
    cs = [eq(Y[c]-X[c])]
    for k,(dx,dy) in enumerate(zip(ds(X),ds(Y))):
        if mask & (1<<k):
            cs.append(OR([ge(-dx),ge(dy-1)]))
    return (order[y,x]&mk(cs)).compact()

def positive(I,X,L,U,ell):
    # At least ell+1 reflections iff that many can be packed in three runs.
    # Within each pair the allowed k form an interval; for a nonempty run we
    # test its actual first and last reflected windows, with no min formula.
    cs = ["n0+n1+n2 = ("+ell.text()+")+1"]
    for m,(i,j) in enumerate(pairs):
        n,k = "n%d"%m,"k%d"%m
        last = "("+k+"+"+n+"-1)"
        ends = [
            f"({L[i].text()}) <= ({X[j].text()})+3*{k}",
            f"({X[j].text()})+3*{last} <= ({U[i].text()})",
            f"({L[j].text()}) <= ({X[i].text()})-3*{last}",
            f"({X[i].text()})-3*{k} <= ({U[j].text()})",
        ]
        cs += [n+" >= 0", OR([n+" = 0",AND(ends)])]
    return (I & mk(["exists (n0,n1,n2,k0,k1,k2 : "+AND(cs)+")"])).compact()

charts = livecharts = memberships = joins = 0
for r in R:
    W = win(G,r)
    seen = nothing
    for o,wide in product(permutations(range(3)),product((0,1),repeat=2)):
        v = [0]*3
        v[o[0]] = r[o[0]]
        top = []
        for i,j,large in zip(o,o[1:],wide):
            gap = (r[j]-r[i])%3 + 3*large
            v[j] = v[i]+gap
            top.append((ge if large else eq)(W[j]-W[i]-gap))
        chart = mk(top)
        assert (chart & seen).empty()
        seen = (seen | chart).compact()
        charts += 1
        mask = sum(1<<k for k,t in enumerate(ds(v)) if t>0)
        for k,delta in enumerate(ds(W)):
            wrong = ge(-delta) if mask & (1<<k) else ge(delta-1)
            assert (chart & mk([wrong])).empty()
        ell = sum((1 if v[j]>v[i] else -1)*
                  (G[j]-G[i]+((r[j]-r[i])//3)) for i,j in pairs)
        L,U = [],[]
        for i in range(3):
            lo = min(range(3),key=lambda j:v[j]+3*(j<i))
            hi = max(range(3),key=lambda j:v[j]-3*(j>i))
            L.append(W[lo]+3*(lo<i))
            U.append(W[hi]-3*(hi>i))
        I,pos = {},{}
        for s in R:
            X = win(H,s)
            I[s] = chart & order[r,s]
            box = mk(top+[ge(f) for i in range(3) for f in (X[i]-L[i],U[i]-X[i])])
            assert box.equals(I[s]), ("rank/box mismatch",r,o,wide,s)
            memberships += 1
            pos[s] = positive(I[s],X,L,U,ell)
        live = [s for s in R if not pos[s].empty()]
        livecharts += bool(live)
        for x in R:
            if not live: break
            bad = I[x]-pos[x]
            for i,j in pairs:
                y = list(x)
                y[i],y[j] = y[j],y[i]
                y = tuple(y)
                if y in live and not bad.empty():
                    bad = (bad-pos[y].then(eligible(x,i,j,mask))).compact()
            if bad.empty(): continue
            for z in live:
                # Ordinary relational composition quantifies z, retaining w.
                model = bad & pos[z].then(order[z,x])
                joins += 1
                if not model.empty():
                    print("MODEL [w heights] -> [x heights]",model.point(),
                          "residues w,x,z",r,x,z,"chart",o,wide,flush=True)
                    raise SystemExit
    assert seen.equals(universe), ("top charts not exhaustive",r)
    print("Covered top residue",r,"cumulative charts",charts,
          "rank/box equalities",memberships,"order joins",joins,
          "seconds",round(monotonic()-clock,2),flush=True)

print("INFEASIBLE in every unbounded branch:",
      charts,"disjoint top charts,",charts*36,"(chart,x residue,z residue) branches,",
      livecharts,"charts with positivity,",memberships,"exact rank/box equalities,",
      joins,"nontrivial order joins.",flush=True)
```
