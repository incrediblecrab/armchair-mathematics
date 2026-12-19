```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import sympy as sp

E=255
p=[1<<i for i in range(8)]
pairs=[p[i]|p[i+4] for i in range(4)]
A,B=pairs[0],pairs[2]
def sub(x,y): return not (x&~y)
def lab(s): return ''.join(str(i+1) for i in range(8) if p[i]&s)
L=[x|y for x,y in combinations(p,2)]
Q={x|y for x,y in combinations(pairs,2)}-{A|B}
H=sorted(Q|{x|y|z for x,y,z in combinations(p,3) if not any(sub(x|y|z,t) for t in Q)})
F=[0]+p+L+H+[E]
inc={l:[h for h in H if sub(l,h)] for l in L}
var=[s for s in L+H if s not in (A,B)]
bit={s:1<<i for i,s in enumerate(var)}
ev=[s for s in var if s in L or sub(A,s) or sub(B,s)]
el=sum(bit[s] for s in L if s in bit)
def event(C,s):
    return sub(C,s) if s in H else not any(sub(C,h) for h in inc[s])
ea,eb=[sum(bit[s] for s in ev if event(C,s)) for C in (A,B)]
def packs(ss,used=0,j=0):
    for i in range(j,len(ss)):
        s,d=ss[i]
        if not (used&d):
            yield (s,)
            for t in packs(ss,used|d,i+1): yield (s,)+t

rules={(bit[l],bit[h]) for l in L if l in bit for h in inc[l]}
tests=[]
for U,G in combinations(F,2):
    if not sub(U,G): continue
    ss=[(s,s&~U) for s in L+H if U!=s!=G and sub(U,s) and sub(s,G)]
    for S in packs(ss):
        k=len(S)-1
        i,j=[int(sub(t,G))+k*int(sub(t,U))-sum(sub(t,s) for s in S) for t in (A,B)]
        assert i in (0,1) and j in (0,1)
        if not j: tests.append((U,G,S,k,i))
        if not (i or j):
            for s,t in combinations(S,2):
                if s in bit and t in bit: rules.add((bit[s]|bit[t],bit.get(U,0)))
rules=sorted(rules)
@lru_cache(None)
def close(x):
    while True:
        old=x
        for req,out in rules:
            if x&req==req:
                if not out: return -1
                x|=out
        if x==old: return x
def gen(x=0,forbid=0,j=0):
    yield x
    for i in range(j,len(ev)):
        b=bit[ev[i]]
        if not x&b:
            z=close(x|b)
            if z>=0 and not z&forbid: yield from gen(z,forbid,i+1)
            forbid|=b

# Enumerate the stabilizer explicitly, including exchange of the two marks.
group=[]
for perm in permutations(range(4)):
    if {perm[0],perm[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(perm[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        def image(s): return sum(t for i,t in enumerate(im) if s&p[i])
        assert {image(s) for s in H}==set(H)
        group.append({s:bit[image(s)] for s in var})
def orbit(x):
    support=[s for s in var if x&bit[s]]
    return {sum(g[s] for s in support) for g in group}

def bounds(x,u):
    lo={s:2 if s==E or x&bit.get(s,0) else 0 for s in F}
    hi={s:2 if lo[s]==2 else 1 if s in ev else 2 if s in var else 0 for s in F}
    while True:
        old=(lo.copy(),hi.copy())
        for U,G,S,k,i in tests:
            slack=hi[G]+k*hi[U]+u*i-sum(lo[s] for s in S)
            if slack<0: return None
            for s in S: hi[s]=min(hi[s],lo[s]+slack)
            lo[G]=max(lo[G],hi[G]-slack)
            if k: lo[U]=max(lo[U],hi[U]-slack//k)
        if old==(lo,hi): return lo,hi

v=sp.Symbol("v")
def C2(t): return t*(t-1)*sp.Rational(1,2)
def C3(t): return t*(t-1)*(t-2)*sp.Rational(1,6)
def VP(h,u,v):
    t={s:h[s]+u*sub(A,s)+v*int(sub(B,s)) for s in F}
    a=t[E]
    V=a**3-sum(t[s]**3 for s in H)
    P=C3(a-1)-sum(C3(t[s]) for s in H)
    for l in L:
        b,k=t[l],len(inc[l])-1
        delta=a+k*b-sum(t[s] for s in inc[l])
        V+=k*b**3-3*delta*b**2
        P+=(1-delta)*C2(b)+k*C3(b)
    return sp.expand(V),sp.expand(P)

def integer_witnesses(t):
    # At v=2 every interval budget is at most 6; enumerate exact compositions.
    @lru_cache(None)
    def comps(n,m):
        if m==1: return [(n,)]
        return [(a,)+b for a in range(n+1) for b in comps(n-a,m-1)]
    found=0
    for U,G in combinations(F,2):
        if not sub(U,G): continue
        coords=[e for e in p if (G&~U)&e]
        constraints=[([i for i,e in enumerate(coords) if s&e],t[s]-t[U])
                     for s in F if U!=s!=G and sub(U,s) and sub(s,G) and t[s]>t[U]]
        n=t[G]-t[U]
        if n<0 or not any(all(sum(w[i] for i in I)>=d for I,d in constraints)
                          for w in comps(n,len(coords))):
            return found,(lab(U),lab(G))
        found+=1
    return found,None

xs=set(gen())
reps={min(orbit(x)) for x in xs}
assert all(orbit(x)<=xs for x in reps)
print("rules, group, labeled projections, orbits:",len(rules),len(group),len(xs),len(reps))
out=Counter()
boundaries=[]
for x in sorted(xs):
    ma,mb,n=[(x&y).bit_count() for y in (ea,eb,el)]
    assert n==ma*mb
    for u in range(2,mb):
        assert ma<2
        res=bounds(x,u)
        if res is None:
            out[ma,mb,u,"packing contradiction"]+=1
            continue
        lo,hi=res
        assert lo==hi
        V,P=VP(lo,u,v)
        assert P==sp.expand((u-mb)*(v-ma))
        out[ma,mb,u,str((V,P))]+=1
        boundaries.append((x,lo,u))
print("all negative strips oriented by u<mB (v free):")
for k,val in sorted(out.items()): print(k,val)
print("distinct boundary orbits:",len({min(orbit(x)) for x,_,_ in boundaries}))
for x,lo,u in boundaries:
    print("height-two lines", [lab(s) for s in L if lo[s]==2],
          "integer interval witnesses at v=2:",integer_witnesses({s:lo[s]+u*sub(A,s)+2*sub(B,s) for s in F}))
```
