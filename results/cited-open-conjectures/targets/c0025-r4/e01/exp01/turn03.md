```python
from pathlib import Path
from shutil import which
from time import monotonic
from math import gcd, isqrt, lcm, prod
from fractions import Fraction
from collections import Counter
from functools import lru_cache
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
def log(*args):
    print(round(monotonic()-start, 2), *args, flush=True)

for directory, pattern in [
    ("/usr/share/gap/pkg", "*tbl*"), ("/usr/local/share/gap/pkg", "*tbl*"),
    ("/var/cache/apt/archives", "*character-tables*"), (".", "**/cto*.tbl*"),
    ("/usr/share", "sagemath*"), ("/opt/homebrew/opt", "gap*")]:
    log("table lookup", directory, list(map(str, Path(directory).glob(pattern)))[:12])
log("backends", {s:which(s) for s in ("gap","sage","magma","julia","gp")})

I = tuple(range(24))
def mul(p,q): return tuple(p[i] for i in q)
def arr(p): return tuple(p.array_form)
def cycles(p):
    seen = set()
    cs = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                c.append(i)
                seen.add(i)
                i = p[i]
            cs.append(c)
    return sorted(cs,key=lambda c:-len(c))
a = Permutation(list(range(1,23)) + [0,23])
b = Permutation([[i-1 for i in c] for c in
    [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]],size=24)
M = PermutationGroup(a,b)
assert M.order() == 10200960
K22 = M.stabilizer(22)
assert K22.order() == 443520
log("Mathieu groups built")

def move(w,p):
    return sum(1<<p[i] for i in I if w>>i&1)
for exps in ([11,9,7,6,5,1,0],[11,10,6,5,4,2,0]):
    poly = sum(1<<i for i in exps)
    code = [0]
    for i in range(12):
        row = poly<<i
        row |= (row.bit_count()%2)<<23
        code += [w^row for w in code]
    S = set(code)
    if all(move(w,arr(b)) in S for w in code):
        break
else:
    raise ValueError("No invariant Golay code")
assert len(S)==4096 and min(w.bit_count() for w in S if w)==8
assert all(move(w,arr(a)) in S for w in code)
log("Golay polynomial exponents",exps)

# Build one strong generating set for the chosen base, rather than
# recursively feeding raw Schreier generators to another stabilizer.
def chain(K,cs):
    points = [x for c in cs for x in c]
    base,sg = K.schreier_sims_incremental(base=points)
    assert base == points
    gens = [arr(s) for s in sg if not s.is_identity]
    levels = []
    for c in cs:
        for j,x in enumerate(c):
            if not gens: break
            trans = {x:I}
            queue = [x]
            for z in queue:
                for s in gens:
                    y = s[z]
                    if y not in trans:
                        trans[y] = mul(s,trans[z])
                        queue.append(y)
            levels.append((x,c[j-1] if j else None,len(c),trans))
            gens = [s for s in gens if s[x]==x]
        if not gens: break
    assert prod(len(tr) for x,prev,n,tr in levels)==K.order()
    return levels

def tester(K,p):
    levels = chain(K,cycles(p))
    def count(q,one=False):
        periods = {x:len(c) for c in cycles(q) for x in c}
        def go(i,r):
            if i==len(levels):
                return int(all(r[p[x]]==q[r[x]] for x in I))
            x,prev,n,tr = levels[i]
            if prev is not None:
                t = tr.get(r.index(q[r[prev]]))
                return 0 if t is None else go(i+1,mul(r,t))
            ans = 0
            for z,t in tr.items():
                if periods[r[z]]==n:
                    ans += go(i+1,mul(r,t))
                    if one and ans: return 1
            return ans
        return go(0,I)
    return count

def rational_rows(K,name):
    rng = Random(2471)
    K.schreier_sims()
    trs = [[arr(v) for v in level.values()] for level in K.basic_transversals]
    order = int(K.order())
    rows = [(1,I,1)]
    mass = 1
    stores = {}
    for trial in range(1200):
        p = I
        for tr in trs: p = mul(p,rng.choice(tr))
        n = lcm(*(len(c) for c in cycles(p)))
        if n==1: continue
        old = stores.setdefault(n,[])
        if len(old) >= (2 if name=="M22" and n==4 else 1): continue
        units = [k for k in range(1,n) if gcd(n,k)==1]
        powers = [I]
        for j in range(1,n): powers.append(mul(p,powers[-1]))
        if any(f(powers[k],True) for f in old for k in units): continue
        f = tester(K,p)
        cent = f(p)
        inner = 1 + sum(f(powers[k],True) for k in units[1:])
        size,rem = divmod(order*len(units),cent*inner)
        assert not rem
        old.append(f)
        rows.append((n,p,size))
        mass += size
        log(name,"rational class",n,"centralizer",cent,"size",size,"covered",mass)
        if mass==order: return rows
        assert mass<order
    raise ValueError((name,"uncovered mass",order-mass))

@lru_cache(None)
def ways(t,N,T):
    if N<0 or T*T>N*sum(l for l,r in t): return 0
    if not t: return int(N==T==0)
    l,r = t[0]
    b = isqrt(N//l)
    return sum(ways(t[1:],N-l*x*x,T-l*x)
               for x in range(-b+(r+b)%4,b+1,4))

def fixed(p,action):
    mc = action=="McL"
    norm = 48 if action=="Co2" else 32
    special = {23,22} if mc else {23}
    assert all(p[i]==i for i in special)
    masks = [(sum(1<<i for i in c),len(c)) for c in cycles(p) if c[0] not in special]
    sigs = Counter()
    for w in code:
        if any((w&mask) not in (0,mask) for mask,l in masks): continue
        for m in (0,1):
            t = tuple(sorted(((l,m+2*bool(w&mask)) for mask,l in masks),reverse=True))
            sigs[m,t,m+2*((w>>23)&1),m+2*((w>>22)&1) if mc else 0] += 1
    ans = 0
    for (m,t,r,s),mult in sigs.items():
        bnd = isqrt(norm)
        for z in range(-bnd+(r+bnd)%4,bnd+1,4):
            total = 8+(4*z if action=="Co2" else -4*z)
            if total%8 != 4*m: continue
            y = -2-z if mc else 0
            if mc and y%4!=s: continue
            ans += mult*ways(t,norm-z*z-y*y,total-z-y)
    return ans

for h,K,actions in [("M22",K22,[("McL",2025)]),
                    ("M23",M,[("Co3",48600),("Co2",4147200)])]:
    rows = rational_rows(K,h)
    for g,degree in actions:
        counts = sorted((n,size,fixed(p,g)) for n,p,size in rows)
        log(g,h,"(order, H-rational-class size, fixed points)",counts)
        assert counts[0]==(1,1,degree) and all(k>0 for n,s,k in counts)
        order = int(K.order())*degree
        # The permutations with k fixed cosets occur in exactly k conjugate stabilizers.
        non = sum(Fraction(degree*s,k) for n,s,k in counts)
        assert non.denominator==1
        D = order-int(non)
        log(g,h,"degree",degree,"|G|",order,"D",D,
            "delta",Fraction(D,order),"margin",325*D-89*order)
        ways.cache_clear()
```
