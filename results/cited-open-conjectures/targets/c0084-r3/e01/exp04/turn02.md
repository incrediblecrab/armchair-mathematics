```python
from itertools import permutations, combinations, product
from ctypes import *
from ctypes.util import find_library
from importlib.util import find_spec

print("Exact arithmetic backends:", {s:find_library(s) for s in ("isl","z3","ppl")}, 
      {s:bool(find_spec(s)) for s in ("islpy","z3")}, flush=True)
if not find_library("isl"):
    raise SystemExit
lib = CDLL(find_library("isl"))
P, S = c_void_p, c_char_p
def bind(name, result, *args):
    f = getattr(lib,"isl_"+name)
    f.argtypes, f.restype = list(args), result
    return f
ctx = bind("ctx_alloc",P)()
reads = bind("set_read_from_str",P,P,S)
readm = bind("map_read_from_str",P,P,S)
copy = bind("set_copy",P,P)
sub = bind("set_subtract",P,P,P)
inter = bind("set_intersect",P,P,P)
union = bind("set_union",P,P,P)
apply = bind("set_apply",P,P,P)
coalesce = bind("set_coalesce",P,P)
empty0 = bind("set_is_empty",c_int,P)
release = bind("set_free",P,P)
def empty(x):
    assert x
    b = empty0(x)
    assert b in (0,1)
    return bool(b)
def parse(f,s):
    z = f(ctx,s.encode())
    if not z: raise ValueError(s)
    return z
def lin(a, names):
    return "(" + "".join(str(a[0]) if i==0 else ("%+d%s"%(v,names[i-1]) if v else "")
                         for i,v in enumerate(a)) + ")"
def test(label, w, rays, J):
    n = len(w)
    nr = len(rays)
    piw = tuple((v-1)%n+1 for v in w)
    hw = tuple((v-1)//n for v in w)
    perms = list(permutations(range(1,n+1)))
    pairs = list(combinations(range(n),2))
    names = ["u%d"%i for i in range(nr)]
    h = ["h%d"%i for i in range(n)]
    t = ["t%d"%i for i in range(n)]
    variables = names+h
    fmt = lambda a: lin(a,variables)
    def setdef(conds):
        return parse(reads,"{ ["+",".join(variables)+"] : "+" and ".join(conds)+" }")
    def add(a,b): return tuple(x+y for x,y in zip(a,b))
    def diff(a,b): return tuple(x-y for x,y in zip(a,b))
    full = 2**n-1
    masks = range(1,full)
    size = 1+nr+n
    # cap(pi,A) is affine on this whole cone of tops: verify the order
    # used for largest H sums cannot change along any parameter ray.
    caps = {pi:{} for pi in perms}
    def elem(i,p,r): return ((w[i]-r)//n + (i<p),) + tuple(g[i] for g in rays)
    for p,r in product(range(1,n+1),repeat=2):
        es = sorted([elem(i,p,r) for i in range(n)],reverse=True)
        assert all(all(x>=y for x,y in zip(a,b)) for a,b in zip(es,es[1:]))
        for pi in perms:
            for A in masks:
                inds = [i for i in range(n) if (A>>i)&1]
                adj = sum((i<p)-(pi[i]<r) for i in inds)
                v = tuple(map(sum,zip(*es[:len(inds)]))) + (0,)*n
                v = (v[0]-adj,)+v[1:]
                old = caps[pi].get(A,v)
                assert old[1:]==v[1:]
                caps[pi][A] = min(old,v)
    L = (0,)*size
    for i,j in pairs:
        term = ((w[j]-w[i])//n,) + tuple(g[j]-g[i] for g in rays) + (0,)*n
        assert min(term)>=0 or max(term)<=0
        L = add(L,tuple(map(abs,term)))
    def subset(A):
        return (0,)*(1+nr)+tuple((A>>i)&1 for i in range(n))
    common = [u+">=0" for u in names] + ["+".join(h)+"=0"]
    def maximal(pi):
        return ["%s%s%s"%(h[i],">=" if pi[i]>pi[i+1] else ">",h[i+1]) for i in J]
    dom, pos, posM, zeroM = {},{},{},{}
    for pi in perms:
        c = caps[pi]
        D = common+[fmt(diff(c[A],subset(A)))+">=0" for A in masks]
        dom[pi] = setdef(D)
        # min U + min(-lower) + 1 is always nonnegative at z <= w.
        # At k=h_i-h_j the heights do not change. Swapping residues
        # can tighten a cap by at most one, and only on one side.
        forms = {diff((len(pairs)-1,)+(0,)*(size-1),L)}
        for i,j in pairs:
            s = list(pi)
            s[i],s[j] = s[j],s[i]
            cs = caps[tuple(s)]
            for a,b in ((i,j),(j,i)):
                bounds = []
                for A in masks:
                    if A>>a&1 and not A>>b&1:
                        B = A^(1<<i)^(1<<j)
                        bounds.append(diff(cs[A],subset(B)))
                forms = {add(v,d) for v in forms for d in bounds}
        # q>=1 iff EVERY affine sum selecting one bound per side is >=0.
        pos[pi] = setdef(D + [fmt(v)+">=0" for v in forms])
        MJ = setdef(common+maximal(pi))
        posM[pi] = inter(copy(pos[pi]),copy(MJ))
        zeroM[pi] = sub(inter(copy(dom[pi]),MJ),copy(pos[pi]))
    totals = [0,0,0]
    for pi in perms:
        anyup, maxup = setdef(["0=1"]),setdef(["0=1"])
        for i,j in pairs:
            s = list(pi)
            s[i],s[j] = s[j],s[i]
            s = tuple(s)
            # Map FROM a positive target h TO a potential source t.
            # The right reflection interchanges positions i and j+nk.
            # k=h_i-t_j, and higher length means source values at
            # those positions occur in the same order as the positions.
            rel = [h[d]+"="+t[d] for d in range(n) if d not in (i,j)]
            rel += ["+".join(t)+"=0", 
                    "((%s >= %s and %d+%d%s > %d+%d%s) or (%s < %s and %d+%d%s < %d+%d%s))"
                    %(h[i],t[j],s[i],n,h[i],pi[i],n,t[i],
                      h[i],t[j],s[i],n,h[i],pi[i],n,t[i])]
            mtxt = "{ ["+",".join(names+h)+"] -> ["+",".join(names+t)+"] : "+" and ".join(rel)+" }"
            anyup = union(anyup,apply(copy(pos[s]),parse(readm,mtxt)))
            maxup = union(maxup,apply(copy(posM[s]),parse(readm,mtxt)))
        allbad = inter(copy(zeroM[pi]),anyup)
        found = inter(copy(zeroM[pi]),maxup)
        missed = sub(copy(allbad),copy(found))
        totals = [a+int(not empty(b)) for a,b in zip(totals,(allbad,found,missed))]
        if not empty(missed):
            point = bind("set_sample_point",P,P)(copy(missed))
            print("MISSED point",label,pi,bind("point_to_str",S,P)(point),flush=True)
        for v in (allbad,found,missed): release(v)
    print(label,"base",w,"height rays",rays,"length coeffs",L[:1+nr],
          "source residue classes with any / maximal / missed positive up:",totals,flush=True)
test("3A a>b", (5,-2,3), [(1,-1,0),(2,-1,-1)], [0])
test("3A a=b", (8,-2,0), [(2,-1,-1)], [0])
test("3B", (7,-7,6), [(2,-3,1)], [0])
```
