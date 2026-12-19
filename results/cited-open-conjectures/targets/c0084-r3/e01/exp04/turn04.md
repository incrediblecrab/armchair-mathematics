```python
from ctypes import *
from ctypes.util import find_library
from itertools import permutations, combinations, product

# Resolve the only branch with positive upward edges: N=3, a=b>=1.
# ISL parameters: a. Set coordinates: h0,h1,k, with h2=-h0-h1.
lib = CDLL(find_library("isl"))
P, S = c_void_p, c_char_p
def bind(name, ret, *args):
    f = getattr(lib,"isl_"+name)
    f.argtypes, f.restype = list(args), ret
    return f
ctx = bind("ctx_alloc",P)()
read = bind("set_read_from_str",P,P,S)
cp = bind("set_copy",P,P)
sub = bind("set_subtract",P,P,P)
meet = bind("set_intersect",P,P,P)
join = bind("set_union",P,P,P)
proj = bind("set_project_out",P,P,c_int,c_uint,c_uint)
coal = bind("set_coalesce",P,P)
red = bind("set_remove_redundancies",P,P)
eq = bind("set_detect_equalities",P,P)
isempty = bind("set_is_empty",c_int,P)
show = bind("set_to_str",S,P)
def make(conds):
    z = read(ctx,("[a] -> { [h0,h1,k] : "+" and ".join(conds)+" }").encode())
    assert z
    return z
def src(z): return coal(proj(cp(z),3,2,1))
def simple(z): return coal(red(eq(z)))
def empty(z):
    assert z
    b = isempty(z)
    assert b in (0,1)
    return bool(b)

Z = (0,)*5
def add(*xs): return tuple(map(sum,zip(*xs)))
def neg(x): return tuple(-i for i in x)
def minus(x,y): return add(x,neg(y))
def const(i): return (i,0,0,0,0)
def fmt(x):
    return "(" + str(x[0])+ "".join("%+d%s"%(i,s) for i,s in zip(x[1:],("a","h0","h1","k")) if i)+")"
def ge(x): return fmt(x)+">=0"
def positive(x): return fmt(x)+">0"
h = [(0,0,1,0,0),(0,0,0,1,0),(0,0,-1,-1,0)]
K = (0,0,0,0,1)
pairs = list(combinations(range(3),2))
pis = list(permutations((1,2,3)))
ids = {s:[i for i in range(3) if (s>>i)&1] for s in range(1,7)}
L = (1,6,0,0,0)
base = (2,1,3)
g = (2,-1,-1)
def sw(pi,i,j):
    t = list(pi)
    t[i],t[j]=t[j],t[i]
    return tuple(t)
cap = {pi:{} for pi in pis}
for p,r in product(range(1,4),repeat=2):
    entries = [((base[i]-r)//3+int(i<p),g[i],0,0,0) for i in range(3)]
    entries.sort(key=lambda t:(t[0]+t[1],t[1]),reverse=True)
    assert all(x[1]>=y[1] for x,y in zip(entries,entries[1:]))
    for pi in pis:
        for A,ix in ids.items():
            f = add(*entries[:len(ix)],const(-sum(int(i<p)-int(pi[i]<r) for i in ix)))
            old = cap[pi].get(A,f)
            assert old[1:]==f[1:]
            cap[pi][A] = min(old,f)
def sums(t): return {s:add(*(t[i] for i in ix)) for s,ix in ids.items()}
def domain(pi,H):
    return ["a>=1"]+[ge(minus(cap[pi][s],H[s])) for s in ids]
def pos(pi,H):
    forms = {minus(const(2),L)}
    for i,j in pairs:
        tau = sw(pi,i,j)
        for d,e in ((i,j),(j,i)):
            opts = [minus(cap[tau][s],H[s^(1<<i)^(1<<j)])
                    for s,ix in ids.items() if d in ix and e not in ix]
            forms = {add(x,y) for x in forms for y in opts}
    return [ge(x) for x in sorted(forms)]
def maximal(pi,t):
    return ge(add(t[0],neg(t[1]),const(-int(pi[0]<pi[1]))))
for pi in pis:
    H = sums(h)
    zero = sub(make(domain(pi,H)+[maximal(pi,h)]),make(pos(pi,H)))
    anyup, maxup = src(make(["0=1"])),src(make(["0=1"]))
    rules = []
    for i,j in pairs:
        tau = sw(pi,i,j)
        t = h.copy()
        t[i],t[j] = add(h[j],K),minus(h[i],K)
        F = sums(t)
        # sign of x(j+3k)-x(i) is positive iff this is >=0.
        vdiff = add(t[i],neg(h[i]),const(-int(pi[j]<pi[i])))
        up = "((k>=0 and "+ge(vdiff)+") or (k<0 and "+fmt(vdiff)+"<0))"
        both = meet(cp(zero),make(domain(tau,F)+[up]+pos(tau,F)))
        anyup = join(anyup,src(both))
        mx = meet(cp(both),make([maximal(tau,t)]))
        maxup = join(maxup,src(mx))
        if not empty(mx):
            for d in (0,-1,1,-2,2):
                for name, f in (("constant",const(d)),("h_i-h_j+d",add(minus(h[i],h[j]),const(d)))):
                    hit = src(meet(cp(mx),make([fmt(minus(K,f))+"=0"])))
                    if not empty(hit): rules.append(((i+1,j+1,name,d),hit))
    anyup,maxup = simple(anyup),simple(maxup)
    assert empty(sub(cp(anyup),cp(maxup)))
    if empty(anyup): continue
    text = show(anyup).decode()
    print("source residues",pi,"with positive up (exact set):",text,flush=True)
    one = [label for label,z in rules if empty(sub(cp(anyup),cp(z)))]
    if one:
        print("single (pair,shift rule) detecting all:",one,flush=True)
    else:
        left = cp(anyup)
        active = []
        for label,z in rules:
            if not empty(meet(cp(left),cp(z))):
                active.append(label)
                left = simple(sub(left,cp(z)))
        print("short-shift rules",active,"uncovered:",show(left).decode(),flush=True)

# Independent finite certificate at a=b=1 using the Coxeter subword property.
def length(z):
    return sum(abs((z[j]-z[i])//3) for i,j in pairs)
def rs(z,i):
    a,b,c = z
    return ((c-3,b,a+3),(b,a,c),(a,c,b))[i]
w,x = (8,-2,0),(2,1,3)
v = w
word = []
while length(v):
    i = next(i for i in range(3) if length(rs(v,i))<length(v))
    v = rs(v,i)
    word.append(i)
word.reverse()
Iw = {(1,2,3)}
for i in word:
    Iw |= {rs(v,i) for v in Iw}
def intervals(z):
    out = []
    for i,j in pairs:
        ks = sorted((v[i]-z[j])//3 for v in Iw if (v[i]-z[j])%3==0
                    and all(v[d]==z[d] for d in range(3) if d not in (i,j)))
        assert not ks or ks==list(range(ks[0],ks[-1]+1))
        out.append((ks[0],ks[-1]) if ks else None)
    return out
print("independent subword check: w,word,|Iw|",w,word,len(Iw))
print("x,ell,I12/I13/I23:",x,length(x),intervals(x))
for (i,j),iv in zip(pairs,intervals(x)):
    if iv is None: continue
    for k in range(iv[0],iv[1]+1):
        y = list(x)
        y[i],y[j] = x[j]+3*k,x[i]-3*k
        y = tuple(y)
        if length(y)<=length(x): continue
        ivs = intervals(y)
        q = sum(t[1]-t[0]+1 for t in ivs if t is not None)-length(w)
        print("up (i,j,k),y,ell,MJ,intervals,q:",(i+1,j+1,k),y,length(y),y[0]>y[1],ivs,q)
```
