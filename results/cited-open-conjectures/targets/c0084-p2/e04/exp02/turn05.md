```python
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic

def act(s, p, scale=1):
    u,v = p
    if s == "a": return 2*scale-u,v
    if s == "b": return v,u
    return u,-v

def value(word, p, scale=1):
    for s in reversed(word):
        p = act(s,p,scale)
    return p

# Rebuild an actual lost-diagonal example on the full group, using the
# free orbit of the interior point (2/3,1/3), with coordinates scaled by 3.
o = (2,1)
queue, words = [o], {o:""}
for h in queue:
    if len(words[h]) == 9: continue
    for s in "abc":
        j = act(s,h,3)
        if j not in words:
            queue.append(j)
            words[j] = s+words[h]
w, x, z = "cabcbabac", "ac", "abc"
I = {o}
for s in reversed(w):
    I |= {act(s,h,3) for h in I}

def mirror(p,q):
    u,v = p
    r,s = q
    if p == q: return None
    if v == s and (u+r)%6 == 0: return "u",(u+r)//6
    if u == r and (v+s)%6 == 0: return "v",(v+s)//6
    if r+v == s+u and (r+v)%6 == 0: return "u+v",(r+v)//3
    if r-v == u-s and (r-v)%6 == 0: return "u-v",(r-v)//3

def desc(h):
    return "".join(s for s in "abc" if
                   (j:=value(words[h]+s,o,3)) in words and len(words[j]) < len(words[h]))
def nbr(h):
    return [(m,j) for j in I if (m:=mirror(h,j)) is not None]
X, Z = value(x,o,3), value(z,o,3)
assert Z == value("aba"+x,o,3) and {X,Z} <= I
print("lost-diagonal sample: w,x,z,|I|, mirror, right descents of z",
      w,x,z,len(I),mirror(X,Z),desc(Z))
for h in (X,Z):
    print("full degree by mirror family",words[h],sorted(Counter(m[0] for m,j in nbr(h)).items()))
print("all eligible upward (mirror, reduced word, degree)",
      sorted((m,words[j],len(nbr(j))) for m,j in nbr(X)
             if len(words[j])>len(words[X]) and {"a","c"}<=set(desc(j))),flush=True)

# Independent unbounded degree calculation: for each of the four mirror
# families use the first and last admissible INTEGER mirror parameters.
# These fibers are intervals. An empty fiber contributes zero.
t0 = monotonic()
p = (1,0)
Q, lev, sub = [p], {p:2}, {p:{p}}
for h in Q:
    if lev[h] == 14: continue
    for s in "abc":
        j = act(s,h)
        if j not in lev:
            Q.append(j)
            lev[j] = lev[h]+1
            sub[j] = sub[h] | {act(s,r) for r in sub[h]}

def nums(p):
    u,v = p
    return u,-u,v,-v,u+v,-u-v,u-v,v-u

def key(p):
    u,v = p
    A,m = sorted(map(abs,p),reverse=True)
    return abs(v)>abs(u),u<0,v<0,m>0,A-m>1

def rep(k):
    swap,nu,nv,inner,gap = k
    m = int(inner)
    A = m+(3 if gap else 1)
    u,v = (m,A) if swap else (A,m)
    return -u if nu else u,-v if nv else v

lib = C.CDLL(find_library("isl"))
ptr, cs, ci = C.c_void_p, C.c_char_p, C.c_int
def call(name,args=(),types=None,ret=ptr):
    f = getattr(lib,"isl_"+name)
    f.argtypes,f.restype = [ptr]*len(args) if types is None else types,ret
    out = f(*args)
    if ret == ptr and not out: raise RuntimeError(name)
    return out
ctx = call("ctx_alloc")
def read(t,txt):
    return call(t+"_read_from_str",(ctx,txt.encode()),[ptr,cs])
def cp(t,a):
    return call(t+"_copy",(a,))
def linear(u,v):
    return u,f"-({u})",v,f"-({v})",f"({u})+({v})",f"-({u})-({v})",f"({u})-({v})",f"({v})-({u})"
charts = {}
for k in sorted({key(h) for h in Q}):
    swap,nu,nv,inner,gap = k
    r = rep(k)
    A0,m0 = sorted(map(abs,r),reverse=True)
    A,m = ("-i" if nu else "i"),("-j" if nv else "j")
    if swap: A,m = m,A
    guard = " and ".join(["i<0" if nu else "i>=0","j<0" if nv else "j>=0",
                          f"{m}>=1" if inner else f"{m}=0",
                          f"({A})-({m})>=3" if gap else f"({A})-({m})=1",
                          "(i+j) mod 2=1"])
    length = f"({lev[r]}+2*(({A})-{A0})+({m})-{m0})"
    H = [f"({b}+({A})-{A0}"+(f"+({m})-{m0}" if n>=4 else "")+")"
         for n,b in enumerate(map(max,zip(*(nums(h) for h in sub[r]))))]
    charts[k] = length,H,guard
assert len(charts)==24

def inside(u,v,H):
    return " and ".join(f"({f})<={b}" for f,b in zip(linear(u,v),H))
def base(H,g):
    return g+" and (x+y) mod 2=1 and "+inside("x","y",H)
ideal = read("map","{ "+"; ".join("[i,j]->[x,y]: "+base(H,g)
                                   for _,H,g in charts.values())+" }")
wrap = read("map","{[i,j,x,y]->[[i,j]->[x,y]]}")
for n,k in enumerate(sorted(charts,key=lambda k:(not(k[3] and k[4]),k)),1):
    length,H,g = charts[k]
    b = base(H,g)
    space = "[i,j,x,y]"
    def pw(f):
        return read("pw_aff","{"+space+"->[("+f+")]: "+b+"}")
    q = pw("-"+length)
    for u,v in [("2*t-x","y"),("x","2*t-y"),("2*t-y","2*t-x"),("2*t+y","x-2*t")]:
        fiber = read("map","{"+space+"->[t]: "+b+" and "+inside(u,v,H)+"}")
        lo = call("map_dim_min",(cp("map",fiber),0),[ptr,ci])
        hi = call("map_dim_max",(fiber,0),[ptr,ci])
        count = call("pw_aff_add",(call("pw_aff_sub",(hi,lo)),pw("1")))
        q = call("pw_aff_union_add",(q,count))
    neg = call("pw_aff_pos_set",(call("pw_aff_neg",(cp("pw_aff",q),)),))
    assert call("set_is_empty",(neg,),ret=ci)==1
    pos = call("pw_aff_pos_set",(q,))
    rel = call("map_coalesce",(call("set_unwrap",(call("set_apply",(pos,cp("map",wrap))),)),))
    below = call("map_apply_range",(cp("map",rel),cp("map",ideal)))
    assert call("map_is_equal",(below,rel),ret=ci)==1, k
    print("integer-mirror closure checks",n,"/ 24",round(monotonic()-t0,2),flush=True)
```
