```python
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic

t0 = monotonic()
def act(i, p):
    u,v = p
    return ((2-u,v),(v,u),(u,-v))[i]

def forms(p):
    u,v = p
    return u,-u,v,-v,u+v,-u-v,u-v,v-u

def chart(p):
    u,v = p
    A,m = sorted(map(abs,p), reverse=True)
    return abs(v)>abs(u), u<0, v<0, m>0, A-m>1

p = (1,0)
Q, L, P = [p], {p:2}, {p:{p}}
for w in Q:
    if L[w] == 14: continue
    for s in range(3):
        v = act(s,w)
        if v not in L:
            Q.append(v)
            L[v] = L[w]+1
            P[v] = P[w] | {act(s,r) for r in P[w]}
table = {}
for w in Q:
    A,m = sorted(map(abs,w), reverse=True)
    H = tuple(map(max,zip(*(forms(x) for x in P[w]))))
    row = L[w]-2*A-m, tuple(h-b for h,b in zip(H,[A]*4+[A+m]*4))
    assert table.setdefault(chart(w),row) == row
assert len(table)==24

lib = C.CDLL(find_library("isl"))
ptr, string, integer = C.c_void_p, C.c_char_p, C.c_int
def bind(name, ret, *args):
    f = getattr(lib,"isl_"+name)
    f.restype, f.argtypes = ret,args
    return f
ctx = bind("ctx_alloc",ptr)()
def obj(name, *args, types=None):
    f = bind(name,ptr,*(types or [ptr]*len(args)))
    out = f(*args)
    if not out: raise RuntimeError(name)
    return out
def read(kind,text):
    return obj(kind+"_read_from_str",ctx,text.encode(),types=[ptr,string])
def dup(kind,x): return obj(kind+"_copy",x)
def both(kind,op,a,b):
    return obj(kind+"_"+op,dup(kind,a),dup(kind,b))
def equal(kind,a,b):
    r = bind(kind+"_is_equal",integer,ptr,ptr)(a,b)
    assert r>=0
    return bool(r)
def guard(k):
    swap,nu,nv,inner,gap = k
    U,V = ("-i" if nu else "i"),("-j" if nv else "j")
    A,m = (V,U) if swap else (U,V)
    g = " and ".join(["i<0" if nu else "i>=0","j<0" if nv else "j>=0",
                      f"{m}>=1" if inner else f"{m}=0",
                      f"({A})-({m})>=3" if gap else f"({A})-({m})=1",
                      "(i+j) mod 2 = 1"])
    return A,m,g
F = ["x","-x","y","-y","x+y","-x-y","x-y","y-x"]
def data(k):
    A,m,g = guard(k)
    c,h = table[k]
    length = f"(2*({A})+({m})+({c}))"
    H = [f"(({A})+({b}))" if i<4 else f"(({A})+({m})+({b}))"
         for i,b in enumerate(h)]
    base = g+" and (x+y) mod 2=1 and "+" and ".join(f"({f})<={t}" for f,t in zip(F,H))
    return length,H,base
keys = sorted(table)
level = read("map","{ "+"; ".join("[i,j]->[n]: "+guard(k)[2]+" and n="+data(k)[0]
                                   for k in keys)+" }")
ideal = read("map","{ "+"; ".join("[i,j]->[x,y]: "+data(k)[2] for k in keys)+" }")
domain = read("set","{ [i,j]: (i+j) mod 2=1 }")
origin = read("set","{ [1,0] }")
assert equal("set",obj("map_domain",dup("map",level)),domain)
assert equal("set",obj("map_domain",dup("map",ideal)),domain)
def cut(m,side,ss):
    return obj("map_intersect_"+side,dup("map",m),dup("set",ss))
def dom(m): return obj("map_domain",m)
def ran(m): return obj("map_range",m)
assert equal("set",ran(cut(ideal,"domain",origin)),origin)
assert equal("set",dom(cut(level,"range",read("set","{[n]:n<=2}"))),origin)
assert equal("set",ran(cut(level,"domain",origin)),read("set","{[2]}"))
seen = origin
for gen in ("2-i,j","j,i","i,-j"):
    s = read("map","{[i,j]->["+gen+"]}")
    ls = both("map","apply_range",s,level)
    pair = both("map","flat_range_product",level,ls)
    assert equal("map",pair,cut(pair,"range",read("set","{[n,m]: -1<=n-m<=1}")))
    des = dom(cut(pair,"range",read("set","{[n,m]: n=m+1}")))
    seen = both("set","union",seen,des)
    smaller = cut(both("map","apply_range",s,ideal),"domain",des)
    closure = both("map","union",smaller,both("map","apply_range",smaller,s))
    assert equal("map",cut(ideal,"domain",des),closure)
assert equal("set",seen,domain)
print("UNBOUNDED chart certificate passed: base point, orbit coverage, 1-Lipschitz lengths,",
      "descent at every nonbase point, exact subword recursion at every descent for all 3 generators.",
      "elapsed",round(monotonic()-t0,2),flush=True)

# For each chart try the stronger statement: the positive cosets form a Bruhat
# lower ideal. Construct the exact positive set by summing eight ray capacities.
# The continuous bounds are integers scaled by 2; floor only AFTER taking min.
rays = [(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1)]
def positive_map(k):
    length,H,base = data(k)
    space = " [i,j,x,y] "
    def pw(expr):
        return read("pw_aff","{"+space+"->[("+expr+")] : "+base+"}")
    total = pw("2-"+length)
    for r in rays:
        slopes = forms(r)
        diag = all(r)
        terms = [f"{2//s}*({h}-({f}))" for s,h,f in zip(slopes,H,F) if s>0]
        expr = "min("+",".join(terms)+")"
        if diag: expr = f"({expr}+2)"
        # Both types use divisor 4: axial terms already have a factor 2.
        ray = pw("floor(("+expr+")/4)")
        total = obj("pw_aff_add",total,ray)
    pos = obj("pw_aff_pos_set",total)
    # [i,j,x,y] -> [[i,j]->[x,y]], then unwrap.
    wrap = read("map","{[i,j,x,y]->[[i,j]->[x,y]]}")
    return obj("map_coalesce",obj("set_unwrap",obj("set_apply",pos,wrap)))

# Hardest-looking unbounded charts first. Check each positive z's ENTIRE
# principal ideal, not just reflection neighbors or eligible neighbors.
keys.sort(key=lambda k:(not (k[3] and k[4]),k))
for n,k in enumerate(keys,1):
    start = monotonic()
    pos = positive_map(k)
    projected = both("map","apply_range",pos,ideal)
    ok = equal("map",pos,projected)
    print("downward closure", n,k,ok,"seconds",round(monotonic()-start,2),flush=True)
    if not ok:
        bad = both("map","subtract",projected,pos)
        sample = obj("map_sample",bad)
        f = bind("basic_map_to_str",string,ptr)
        print("sample zero below positive",f(sample).decode(),flush=True)
        break
print("finished",round(monotonic()-t0,2))
```
