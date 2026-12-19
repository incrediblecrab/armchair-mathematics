```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

I = tuple(range(24))
def mul(p,q): return tuple(p[i] for i in q)
def cycles(p):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            out.append(c)
    return sorted(out, key=lambda c:-len(c))

a = Permutation(list(range(1,23))+[0,23])
b = Permutation([[i-1 for i in c] for c in
    [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]], size=24)
M = PermutationGroup(a,b)
assert M.order() == 10200960
M.schreier_sims()
trans = [[tuple(x.array_form) for x in d.values()] for d in M.basic_transversals]
# Turn 3 certified every listed rational class except the involution.
sizes = {1:1,2:3795,3:56672,4:318780,5:680064,6:850080,7:1457280,
         8:1275120,11:1854720,14:1457280,15:1360128,23:887040}
rng = Random(2471)
reps = {1:I}
for _ in range(500):
    p = I
    for tr in trans: p = mul(p,rng.choice(tr))
    n = lcm(*(len(c) for c in cycles(p)))
    q = I
    for j in range(1,n):
        q = mul(q,p)
        reps.setdefault(n//gcd(j,n),q)
    if reps.keys()==sizes.keys(): break
assert reps.keys()==sizes.keys() and sum(sizes.values())==M.order()

# Certify the residual mass by a single conjugacy class of involutions.
p = reps[2]
cs = cycles(p)
pts = [i for c in cs for i in c]
base,sg = M.schreier_sims_incremental(base=pts)
assert base==pts
gens = [tuple(g.array_form) for g in sg if not g.is_identity]
levels = []
for c in cs:
    for j,x in enumerate(c):
        if not gens: break
        tr = {x:I}
        queue = [x]
        for z in queue:
            for g in gens:
                y = g[z]
                if y not in tr:
                    tr[y] = mul(g,tr[z])
                    queue.append(y)
        levels.append((x,c[j-1] if j else None,tr))
        gens = [g for g in gens if g[x]==x]
assert prod(len(tr) for x,z,tr in levels)==M.order()
def central(i,r):
    if i==len(levels): return int(mul(p,r)==mul(r,p))
    x,z,tr = levels[i]
    if z is not None:
        t = tr.get(r.index(p[r[z]]))
        return 0 if t is None else central(i+1,mul(r,t))
    return sum(central(i+1,mul(r,t)) for y,t in tr.items()
               if (p[r[y]]==r[y])==(p[x]==x))
c2 = central(0,I)
assert c2*sizes[2]==M.order()
print("M23 residual involution centralizer",c2,flush=True)

poly = sum(1<<j for j in [11,10,6,5,4,2,0])
code = [0]
for i in range(12):
    row = poly<<i
    row |= (row.bit_count()%2)<<23
    code += [w^row for w in code]
S = set(code)
assert len(S)==4096 and min(w.bit_count() for w in S if w)==8
for g in (a,b):
    gp = g.array_form
    assert all(sum(1<<gp[i] for i in I if w>>i&1) in S for w in code)

@lru_cache(None)
def ways(t,N,T):
    if N<0 or T*T>N*sum(l for l,r in t): return 0
    if not t: return int(N==T==0)
    l,r = t[0]
    bnd = isqrt(N//l)
    return sum(ways(t[1:],N-l*x*x,T-l*x)
               for x in range(-bnd+(r+bnd)%4,bnd+1,4))

def leech_fixed(p,g):
    N = 32 if g=="Co3" else 48
    masks = [(sum(1<<i for i in c),len(c)) for c in cycles(p) if c!=[23]]
    sigs = Counter()
    for w in code:
        if any((w&mask) not in (0,mask) for mask,l in masks): continue
        for m in (0,1):
            t = tuple(sorted(((l,m+2*bool(w&mask)) for mask,l in masks),reverse=True))
            sigs[m,t,m+2*((w>>23)&1)] += 1
    ans = 0
    for (m,t,r),mult in sigs.items():
        bnd = isqrt(N)
        for z in range(-bnd+(r+bnd)%4,bnd+1,4):
            total = 8+(-4*z if g=="Co3" else 4*z)
            if total%8==4*m: ans += mult*ways(t,N-z*z,total-z)
    return ans

for g,degree in [("Co3",48600),("Co2",4147200)]:
    rows = [(n,sizes[n],leech_fixed(reps[n],g)) for n in sorted(sizes)]
    print(g,"(order, H-rational-class size, fixed points)",rows,flush=True)
    assert rows[0]==(1,1,degree) and all(k>0 for n,s,k in rows)
    order = degree*sum(sizes.values())
    non = sum(F(degree*s,k) for n,s,k in rows)
    assert non.denominator==1
    D = order-int(non)
    print(g,"order",order,"D",D,"delta",F(D,order),"margin",325*D-89*order,flush=True)
    ways.cache_clear()

# Fi22: the 693 other transpositions commuting with the base
# transposition are the isotropic lines of the natural PSU6(2) module.
# Compute their fixed-point distribution over SU6(2) by unitary
# rational canonical form. Central scalars do not affect this action.
A = [2**d-(-1)**d for d in range(1,7)]
L = lcm(*A)
orbits = []
seen = set()
for a0 in A:
    for j in range(a0):
        x = j*(L//a0)
        if x in seen: continue
        orbit = []
        while x not in seen:
            orbit.append(x)
            seen.add(x)
            x = -2*x%L
        assert x==orbit[0]
        orbits.append(orbit)

def parts(n,hi):
    if n==0:
        yield ()
    for k in range(min(n,hi),0,-1):
        for t in parts(n-k,k): yield (k,)+t

U = 2**15*prod(A)
SU = U//3
choices = []
for orbit in orbits:
    d = len(orbit)
    opts = []
    for m in range(1,6//d+1):
        for t in parts(m,m):
            cen = F(2**(d*sum(sum(x>=i for x in t)**2 for i in range(1,max(t)+1))))
            for mult in Counter(t).values():
                for j in range(1,mult+1):
                    cen *= 1-F((-1)**(d*j),2**(d*j))
            assert cen.denominator==1
            r = len(t)-t.count(1)
            u = t.count(1)
            iso = (4**r*((4**u+(-2)**u)//2)-1)//3 if d==1 else 0
            opts.append((d*m,(m*sum(orbit))%L,int(cen),iso,all(x==1 for x in t)))
    choices.append(opts)
dist = Counter()
massU = 0
def fill(start,dim,det,cen,k,odd):
    global massU
    if dim==6:
        assert U%cen==0
        massU += U//cen
        if det%L==0: dist[k,odd] += U//cen
        return
    for i in range(start,len(choices)):
        for add,delta,c,f,o in choices[i]:
            if dim+add<=6: fill(i+1,dim+add,det+delta,cen*c,k+f,odd and o)
fill(0,0,0,1,0,True)
assert massU==U and sum(dist.values())==SU
assert sum(s*k for (k,o),s in dist.items())==SU and dist[693,True]==3
print("SU6(2) (fixed isotropic lines, odd order): element counts",sorted(dist.items()),flush=True)
lb22 = sum(F(s*k,SU*(1+k)) for (k,o),s in dist.items())
print("Fi22 lower bound",lb22,"difference",lb22-F(89,325),flush=True)

# For Fi23, delta >= E_{h in 2.U6(2)}[1/(1+fix_3510(h))].
# Write its denominator as 2+k+b, where b counts fixed points in
# the transitive 2816-suborbit, hence E[b]=1. For each odd-order
# quotient element one of its two lifts has b=0 (antipodal pairs).
# Minimize reciprocals over admissible b by a discrete tangent bound.
def min_recip(t,mu,step):
    b = 0
    while F(1,t+b+step)+mu*(b+step)<F(1,t+b)+mu*b:
        b += step
    return F(1,t+b)+mu*b
def fi23_bound(mu):
    v = -mu
    for (k,o),s in dist.items():
        a = min_recip(2+k,mu,2)
        v += F(s,SU)*((a+F(1,2+k))/2 if o else a)
    return v
v,mu = max((fi23_bound(F(1,j*(j+2))),F(1,j*(j+2))) for j in range(2,10))
print("Fi23 lower bound",v,"difference",v-F(89,325),"dual slope",mu,flush=True)
```
