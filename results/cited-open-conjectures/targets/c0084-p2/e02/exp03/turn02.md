```python
import ctypes as C
from ctypes.util import find_library
from itertools import permutations, combinations, product
import sympy as S

lib = C.CDLL(find_library("isl"))
libc = C.CDLL(None)
ptr, ui = C.c_void_p, C.c_uint
def bind(name, result, *args):
    f = getattr(lib, "isl_" + name)
    f.restype, f.argtypes = result, list(args)
    return f

ctx = bind("ctx_alloc", ptr)()
read = bind("set_read_from_str", ptr, ptr, C.c_char_p)
empty = bind("set_is_empty", C.c_int, ptr)
project = bind("set_project_out", ptr, ptr, C.c_int, ui, ui)
union = bind("set_union", ptr, ptr, ptr)
coalesce = bind("set_coalesce", ptr, ptr)
string = bind("set_to_str", ptr, ptr)
release = bind("set_free", ptr, ptr)
libc.free.argtypes = [ptr]
def show(s):
    p = string(s)
    assert p
    text = C.string_at(p).decode()
    libc.free(p)
    return text
def region(coords, conditions):
    text = "{ [" + coords + "] : " + " and ".join(conditions) + " }"
    result = read(ctx, text.encode())
    if not result:
        raise ValueError(text)
    return result

m,a,b,k = S.symbols("m a b k", integer=True)
pairs = list(combinations(range(3), 2))
v = (a,b,-a-b)
def lo(i,r):
    return -m + int(i == 2) + int(r != 3)
def hi(i,r):
    return m - int(r != 1)
def ge(f):
    return "(" + str(S.expand(f)) + " >= 0)"
def box(v,r):
    return [ge(f) for i in range(3) for f in (v[i]-lo(i,r[i]),hi(i,r[i])-v[i])]

# u_i = 3*v_i + r_i. After swapping residues at i,j, the new i-level
# ranges in [A,B] intersect [s-D,s-C], with s=v_i+v_j. This range
# is nonempty: the sums of both lower bounds and of both upper bounds
# are invariant under swapping the residues. Its size is therefore
# 1 + min(B-A,D-C,B+D-s,s-A-C).
def defect_forms(v,r):
    branches = []
    for i,j in pairs:
        A,B = lo(i,r[j]),hi(i,r[j])
        C0,D = lo(j,r[i]),hi(j,r[i])
        s = v[i]+v[j]
        branches.append((B-A,D-C0,B+D-s,s-A-C0))
    best = {}
    for terms in product(*branches):
        f = S.expand(4-4*m+sum(terms))
        constant,linear = f.as_coeff_Add()
        if linear not in best or constant < best[linear]:
            best[linear] = constant
    return [linear+c for linear,c in best.items()]

def zero(forms):
    # Defects in a lower Bruhat interval are nonnegative.
    return "(" + " or ".join(ge(-f) for f in forms) + ")"

bad_m = None
n_empty = 0
for r in permutations((1,2,3)):
    fx = defect_forms(v,r)
    base = ["m >= 2", *box(v,r), zero(fx)]
    x = [3*v[i]+r[i] for i in range(3)]
    zeros = coalesce(region("m,a,b", base+[ge(x[0]-x[1]-1)]))
    print("M_J zero locus, residues", r, ":", show(zeros), flush=True)
    release(zeros)

    for i,j in pairs:
        # Test ALL zero-to-positive upward edges, without requiring the
        # lower or upper endpoint to be a maximal representative.
        h,t = list(v),list(r)
        h[i],h[j] = v[j]+k,v[i]-k
        t[i],t[j] = r[j],r[i]
        yi = 3*h[i]+t[i]
        # Right reflection exchanges the positions i and j+3k (i<j).
        # It is upward iff their position order agrees with their value order.
        upward = "((k >= 0 and "+ge(yi-x[i]-1)+") or (k <= -1 and "+ge(x[i]-yi-1)+"))"
        fy = defect_forms(h,t)
        edges = region("m,a,b,k", base+box(h,t)+[upward]+[ge(f-1) for f in fy])
        status = empty(edges)
        assert status in (0,1)
        n_empty += status
        if not status:
            print("nonempty upward crossing", r, (i+1,j+1), show(coalesce(edges)), flush=True)
            edges = region("m,a,b,k", base+box(h,t)+[upward]+[ge(f-1) for f in fy])
        ms = project(edges, 3, 1, 3)  # isl_dim_set=3; retain m alone
        bad_m = ms if bad_m is None else union(bad_m,ms)

bad_m = coalesce(bad_m)
print("empty residue/pair cases:", n_empty, "/ 18")
print("exact parameter projection for any zero-to-positive upward edge:", show(bad_m))
release(bad_m)
bind("ctx_free", None, ptr)(ctx)
```
