```python
from tempfile import NamedTemporaryFile

source = r'''
import ctypes as C
from ctypes.util import find_library
from itertools import permutations, combinations, product
from functools import lru_cache
from time import monotonic

lib = C.CDLL(find_library("isl"))
ptr = C.c_void_p
def bind(name, result, *args):
    f = getattr(lib, "isl_"+name)
    f.argtypes, f.restype = args, result
    return f
ctx = bind("ctx_alloc", ptr)()
read = bind("map_read_from_str", ptr, ptr, C.c_char_p)
copy = bind("map_copy", ptr, ptr)
free = bind("map_free", ptr, ptr)
empty = bind("map_is_empty", C.c_int, ptr)
coal = bind("map_coalesce", ptr, ptr)
union = bind("map_union", ptr, ptr, ptr)
sub = bind("map_subtract", ptr, ptr, ptr)
apply = bind("map_apply_range", ptr, ptr, ptr)
rp = bind("map_range_product", ptr, ptr, ptr)
ir = bind("map_intersect_range", ptr, ptr, ptr)
wrap = bind("map_wrap", ptr, ptr)
reverse = bind("map_reverse", ptr, ptr)
sample = bind("map_sample", ptr, ptr)
btos = bind("basic_map_to_str", ptr, ptr)
bfree = bind("basic_map_free", ptr, ptr)
err = bind("ctx_last_error_msg", C.c_char_p, ptr)
c_free = C.CDLL(None).free
c_free.argtypes, c_free.restype = [ptr], None

class M:
    def __init__(self, p):
        if not p:
            raise RuntimeError(err(ctx))
        self.p = p
    def __del__(self):
        if hasattr(self, "p"):
            free(self.p)
    def cp(self):
        return copy(self.p)
    def is_empty(self):
        v = empty(self.p)
        assert v in (0,1), err(ctx)
        return bool(v)
    def simplify(self):
        return M(coal(self.cp()))
    def __or__(self, b):
        return M(union(self.cp(), b.cp()))
    def __sub__(self, b):
        return M(sub(self.cp(), b.cp()))
    def then(self, b):
        return M(apply(self.cp(), b.cp()))
    def witness(self):
        b = sample(self.cp())
        assert b, err(ctx)
        t = btos(b)
        s = C.string_at(t).decode()
        c_free(t)
        bfree(b)
        return s

# Source height coordinates are (p,q,-p-q); target heights are (a,b,-a-b).
# All six residue permutations use representatives 1,2,3, so heights sum to 0.
class F(tuple):
    def __add__(self, o):
        if isinstance(o,int): return F((*self[:4], self[4]+o))
        return F(a+b for a,b in zip(self,o))
    __radd__ = __add__
    def __neg__(self): return F(-a for a in self)
    def __sub__(self,o): return self + (-o)
    def __rsub__(self,o): return -self + o
    def __mul__(self,n): return F(v*n for v in self)
    __rmul__ = __mul__
    def text(self):
        s = "".join(("+" if k>0 else "-") + (str(abs(k))+"*" if abs(k)!=1 else "") + v
                    for k,v in zip(self,"pqab") if k)
        if self[4] or not s: s += "%+d"%self[4]
        return s.lstrip("+")
p,q,a,b = [F(int(i==j) for i in range(5)) for j in range(4)]
G,H = (p,q,-p-q),(a,b,-a-b)
residues = list(permutations((1,2,3)))
pairs = list(combinations(range(3),2))
def ge(f): return f.text()+" >= 0"
def eq(f): return f.text()+" = 0"
def mk(clauses):
    t = "{ [p,q] -> [a,b] : "+" and ".join(clauses)+" }"
    return M(read(ctx,t.encode()))
def window(g,r): return [3*h+s for h,s in zip(g,r)]
def ds(u): return (u[2]-u[0]-3, u[0]-u[1], u[1]-u[2])

class Chart:
    def __init__(self,r,order,large):
        self.r = r
        self.key = (r,order,large)
        raw = window(G,r)
        v = [0]*3
        v[order[0]] = r[order[0]]
        self.top = []
        for i,j,wide in zip(order,order[1:],large):
            d = (r[j]-r[i])%3 + 3*wide
            v[j] = v[i]+d
            self.top.append((ge if wide else eq)(raw[j]-raw[i]-d))
        self.dw = sum(1<<j for j,t in enumerate(ds(v)) if t>0)
        self.ell = sum((1 if v[j]>v[i] else -1)*
                       (G[j]-G[i]+((r[j]-r[i])//3)) for i,j in pairs)
        self.lo, self.hi = {},{}
        for i in range(3):
            l = min(range(3),key=lambda j:v[j]+3*(j<i))
            h = max(range(3),key=lambda j:v[j]-3*(j>i))
            for t in (1,2,3):
                self.lo[i,t] = G[l]+int(l<i)+((r[l]-t+2)//3)
                self.hi[i,t] = G[h]-int(h>i)+((r[h]-t)//3)
    def interval(self,s,positive=False):
        L,U = self.lo,self.hi
        cs = self.top + [ge(f) for i,t in enumerate(s)
                         for f in (H[i]-L[i,t],U[i,t]-H[i])]
        if positive:
            opts = []
            for i,j in pairs:
                k = 3-i-j
                l,u = L[i,s[j]],U[i,s[j]]
                ll,uu = L[j,s[i]],U[j,s[i]]
                opts.append((u-l,uu-ll,u+uu+H[k],-H[k]-l-ll))
            # Each k-interval contributes 1+min(opts). The underlying real
            # window-coordinate segment contains the original coordinate,
            # hence the integer count cannot be negative.
            strongest = {}
            for f,g,h in product(*opts):
                v = f+g+h+2-self.ell
                key = v[:4]
                if key not in strongest or v[4]<strongest[key][4]:
                    strongest[key] = v
            cs += [ge(f) for f in strongest.values()]
        return mk(cs)

charts = {r: [Chart(r,o,l) for o in permutations(range(3))
              for l in product((0,1),repeat=2)] for r in residues}
allcharts = [ch for r in residues for ch in charts[r]]

@lru_cache(None)
def down(z,x):
    it = iter(charts[z])
    m = next(it).interval(x)
    for ch in it:
        m = m | ch.interval(x)
    return m.simplify()

@lru_cache(None)
def near(x,i,j,dw):
    # Source y, target x. k=(y_i-x_j)/3. The reflection is upward
    # precisely when the index difference j+3k-i and value difference
    # y_i-x_i have the same sign.
    y = list(x)
    y[i],y[j] = y[j],y[i]
    Y,X = window(G,y),window(H,x)
    c = 3-i-j
    k = G[i]-H[j]
    diff = Y[i]-X[i]
    cs = [eq(G[c]-H[c]),
          "(("+ge(k)+" and "+ge(diff-1)+") or ("+
          ge(-k-1)+" and "+ge(-diff-1)+"))"]
    for s,(dx,dy) in enumerate(zip(ds(X),ds(Y))):
        if (dw>>s)&1:
            cs.append("("+ge(-dx)+" or "+ge(dy-1)+")")
    return mk(cs)

def run(start=0,end=144,seconds=215):
    clock = monotonic()
    tested = withpos = joins = 0
    for ci in range(start,end):
        ch = allcharts[ci]
        pos = {z:ch.interval(z,True) for z in residues}
        live = [z for z in residues if not pos[z].is_empty()]
        if live:
            withpos += 1
            for x in residues:
                bad = ch.interval(x)-pos[x]
                for i,j in pairs:
                    y = list(x)
                    y[i],y[j] = y[j],y[i]
                    y = tuple(y)
                    if y in live and not bad.is_empty():
                        bad = (bad-pos[y].then(near(x,i,j,ch.dw))).simplify()
                if bad.is_empty(): continue
                for z in live:
                    # Keep w common to bad(w,x) and positive(w,z); do not
                    # project away the intermediate witness z before testing order.
                    prodmap = rp(bad.cp(),pos[z].cp())
                    x_le_z = wrap(reverse(down(z,x).cp()))
                    models = M(ir(prodmap,x_le_z))
                    joins += 1
                    if not models.is_empty():
                        print("MODEL [top heights] -> [[x heights] -> [z heights]]",
                              ch.key,x,z,models.witness(),flush=True)
                        return
        tested += 1
        if (ci+1)%12==0 or monotonic()-clock>seconds:
            print("certified charts [%d,%d), positive charts=%d, order joins=%d, %.2fs"
                  %(start,ci+1,withpos,joins,monotonic()-clock),flush=True)
        if monotonic()-clock>seconds:
            return
    print("FINISHED",start,end,"all 36 (x,z) residue pairs per chart infeasible",
          "including empty branches; checked",tested,"charts",flush=True)
'''
with NamedTemporaryFile(mode="w", prefix="affA2_presburger_", suffix=".py", delete=False) as f:
    f.write(source)
    print("Reusable exact computation:", f.name, flush=True)
exec(compile(source, f.name, "exec"))
run()
```
