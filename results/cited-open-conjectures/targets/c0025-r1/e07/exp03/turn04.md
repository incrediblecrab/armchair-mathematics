```python
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.matrices.normalforms import hermite_normal_form
from collections import Counter, defaultdict
from fractions import Fraction as R
from math import gcd, lcm, prod
from functools import lru_cache
import random, time

start = time.monotonic()
I = np.eye(24, dtype=np.int64)
v = np.ones(24, dtype=np.int64); v[23] = 5
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
cb = [(poly << i) | (1 << 23) for i in range(12)]
code = [0]
for b in cb: code += [w ^ b for w in code]
octads = [w for w in code if w.bit_count() == 8]
bits = lambda w: np.array([(w >> i) & 1 for i in range(24)], dtype=np.int64)
T = (1 << 23) | 7
S = 2*I.copy()
for tet in [T]+[o ^ T for o in octads if o & T == T]:
    z = bits(tet); S -= np.outer(z,z)
S[bits(T).astype(bool)] *= -1
def mob(x):
    a,b = (-2,-3) if x == 23 else (-2*x+4,-3*x+4)
    return 23 if b % 23 == 0 else a * pow(b,-1,23) % 23
P = I[:,[mob(i) for i in range(24)]]
u = S@v//2
gens = [4*I[:,[(i+1)%23 for i in range(23)]+[23]],
        4*I[:,[(2*i)%23 for i in range(23)]+[23]],
        S@np.diag(u//(P@u))@P@S]
X = np.array([4*(I[23]+I[i]) for i in range(23)] +
             [2*bits(o) for o in sorted(octads) if o >> 23])
L = 2*X-v
lookup = {tuple(sign*z):i for i,z in enumerate(L) for sign in (-1,1)}
pg = [np.array([lookup[tuple(z)] for z in L@g.T//4],dtype=np.int32) for g in gens]
H = PermutationGroup([Permutation(p.tolist()) for p in pg])
size = 495766656000
assert H.order() == size
B = hermite_normal_form(sp.Matrix(np.array(
    [v,8*I[23]]+[4*(I[i]-I[23]) for i in range(23)]+[2*bits(b) for b in cb]).T))
Bi = B.inv()
mg = []
for g in gens:
    a = Bi*sp.Matrix(g)*B/4
    assert all(x.is_Integer for x in a)
    mg.append(np.array(a,dtype=np.int64).astype(np.uint8)%2)
Gm = np.array(B.T*B/8,dtype=np.int64)
E = np.eye(24,dtype=np.uint8)
idp = np.arange(276,dtype=np.int32)
def fixed(m):
    rows = (m ^ E).copy(); piv = []
    for j in range(24):
        r = len(piv); opts = np.flatnonzero(rows[r:,j])
        if not len(opts): continue
        k = r+opts[0]; rows[[r,k]] = rows[[k,r]]
        mask = rows[:,j].astype(bool); mask[r] = False
        rows[mask] ^= rows[r]; piv.append(j)
    free = sorted(set(range(24))-set(piv))
    e = E[free].astype(np.int64)
    e[:,piv] = rows[:len(piv),free].T
    a = e@Gm@e.T; q = np.diag(a)//2%2; a %= 2; scale = 1
    while np.any(a):
        i,j = np.argwhere(a)[0]
        keep = [k for k in range(len(q)) if k not in (i,j)]
        s,t = a[keep,j],a[keep,i]
        scale *= -2 if q[i] and q[j] else 2
        q = (q[keep]+s*q[i]+t*q[j]+s*t)%2
        a = (a[np.ix_(keep,keep)]+np.outer(s,t)+np.outer(t,s))%2
    return (2**len(free) - (0 if any(q) else scale*2**len(q)))//2
def cycles(p):
    seen = set(); out = []
    for x in range(276):
        if x in seen: continue
        c = []
        while x not in seen:
            seen.add(x); c.append(x); x = int(p[x])
        out.append(c)
    return out
def lengths(cs):
    a = np.empty(276,dtype=np.int32)
    for c in cs: a[c]=len(c)
    return a
def powers(w):
    p=idp; m=E; g=8*I
    for k in map(int,w):
        p=pg[k][p]; m=(mg[k]@m)&1; g=gens[k]@g//4
    n=lcm(*map(len,cycles(p)))
    a=idp; b=E; c=8*I
    for d in range(1,n+1):
        a=p[a]; b=(m@b)&1; c=g@c//8
        if n%d==0: yield (n//d,a,b,c,w,d)
@lru_cache(None)
def units(n): return [i for i in range(1,n+1) if gcd(n,i)==1]
def chain(p):
    cs=cycles(p)
    small=[c for c in cs if len(c)==1]
    rest=sorted((c for c in cs if len(c)>1),key=len,reverse=True)
    seq=(small+rest if len(small)<=4 else rest+small)
    base,sg=H.schreier_sims_incremental(base=[x for c in seq for x in c][:9])
    arr=[np.array(s.array_form,dtype=np.int32) for s in sg if not s.is_identity]
    levels=[]
    for x in base:
        if not arr: break
        tr={x:idp}; queue=[x]
        for y in queue:
            for t in arr:
                z=int(t[y])
                if z not in tr: tr[z]=t[tr[y]]; queue.append(z)
        arr=[s for s in arr if s[x]==x]
        if len(tr)==1: continue
        fix=np.flatnonzero(np.logical_and.reduce([s==idp for s in arr])) if arr else idp
        active=np.zeros(276,dtype=bool); active[fix]=True
        edges=fix[active[p[fix]]]
        levels.append((x,tr,fix,edges))
    assert prod(len(t) for _,t,_,_ in levels)==size
    return levels
def solver(p,q,levels):
    lp=lengths(cycles(p)); lq=lengths(cycles(q))
    def accept(h,fix,edges):
        return (np.array_equal(lq[h[fix]],lp[fix]) and
                np.array_equal(h[p[edges]],q[h[edges]]))
    def witness(i,h):
        if i==len(levels): return h
        x,tr,fix,edges=levels[i]
        for y,t in tr.items():
            if lq[h[y]]!=lp[x]: continue
            k=h[t]
            if accept(k,fix,edges):
                z=witness(i+1,k)
                if z is not None: return z
        return None
    return accept,witness
def conjugate(p,q,n,levels):
    power=idp
    for k in range(1,n+1):
        power=q[power]
        if k in units(n) and solver(p,power,levels)[1](0,idp) is not None:
            return True
    return False
def normalizer(p,n):
    levels=chain(p)
    accept,witness=solver(p,p,levels)
    def orbit(x,gs):
        seen={x}; queue=[x]
        for y in queue:
            for s in gs:
                z=int(s[y])
                if z not in seen: seen.add(z); queue.append(z)
        return seen
    K=[]; C=1
    for i in reversed(range(len(levels))):
        x,tr,fix,edges=levels[i]
        yes={x}; no=set()
        for y,t in tr.items():
            if y in yes or y in no: continue
            a=witness(i+1,t) if accept(t,fix,edges) else None
            if a is None: no.update(orbit(y,K))
            else: K.append(a); yes=orbit(x,K)
        C*=len(yes)
    power=idp; autos=0
    for k in range(1,n+1):
        power=p[power]
        if k in units(n) and (k==1 or solver(p,power,levels)[1](0,idp) is not None):
            autos+=1
    return C,autos

# Orbit certificates already computed in run 3: word, power, normalizer.
oldtext = '''
12101021202021002112 1 240
222220010210112210 1 192
1010121211212210122220 1 192
220101122120021102 1 253
221010212221101211 1 110
120211211200110010 1 252
122111021111011220 1 80
010101211101120001 1 108
220001010200000100 1 120
022111012000202001 1 240
2112202011210221121 1 84
1022210200000100121101211212211 1 576
2110122001222220020 1 192
011111212122102001 1 144
010110001220002201 1 110
001101001112102102 1 80
0021101201120011220 1 240
200200211201001201112222 1 972
2200222211012211120 1 486
012010011122111122120220220112012122212202 1 768
221200011011110102 1 128
120212002202200001 1 252
021102222002200200111 1 144
22121120020200201110200021001202002222102200 1 2592
2110122001222220020 2 8640
12020101102222220122 1 432
020002201100222121 1 216
220200012200212102202201101 1 1200
2202211222210100202121101221011002212110120 1 6000
011111212122102001 3 46080
222021220000101111 1 3072
1221110101121010220202021220120000000212 1 9072
020002201100222121 2 58320
22121120020200201110200021001202002222102200 2 699840
222021220000101111 2 2903040
020002201100222121 3 190080
1221110101121010220202021220120000000212 3 495766656000
'''
def keydata(obj):
    n,p,m,g,w,d=obj
    sig=tuple(sorted(Counter(map(len,cycles(p))).items()))
    # The rational 24-dimensional character is constant on coprime powers.
    return (n,sig,fixed(m),int(np.trace(g))//8)
packets=defaultdict(list); known=[]; pool={}
mass=R(0); delta=R(0)
for line in oldtext.splitlines():
    if not line: continue
    w,d,N=line.split(); d=int(d); N=int(N)
    if w not in pool: pool[w]=list(powers(w))
    obj=next(a for a in pool[w] if a[-1]==d)
    k=keydata(obj); n,sig,F,tr=k
    assert not packets[k]
    packets[k].append([obj,None]); known.append((n,N,F))
    z=R(len(units(n)),N); mass+=z; delta+=z*(1-R(1,F))
assert mass==R(191,192)
def test(obj,deep):
    global mass,delta
    n,p,m,g,w,d=obj
    if n in (1,7,11,23): return
    k=keydata(obj); F=k[2]
    for rec in packets[k]:
        if not deep: return
        old,levels=rec
        if np.array_equal(old[1],p): return
        if levels is None: levels=rec[1]=chain(old[1])
        if conjugate(old[1],p,n,levels): return
    C,A=normalizer(p,n); N=C*A
    z=R(len(units(n)),N)
    print("New cyclic packet",k,"word",w,"power",d,
          "C",C,"induced automorphisms",A,"N",N,"mass",z,flush=True)
    assert 0<z<=1-mass
    mass+=z; delta+=z*(1-R(1,F))
    known.append((n,N,F)); packets[k].append([obj,None])

rng=random.Random(2438386560)
entries=[a for vec in pool.values() for a in vec]
for i in range(4000):
    if i: entries=list(powers(''.join(str(rng.randrange(3)) for _ in range(rng.randrange(28,85)))))
    for obj in entries:
        n=obj[0]
        # First use fresh signatures at every order, then actively resolve
        # collisions among 2-power packets before testing other small orders.
        deep=(n in (4,8)) or (i>100 and n in (3,6,9,10,12,15,18,24))
        test(obj,deep)
        if mass==1: break
    if mass==1 or time.monotonic()-start>235: break
print("searched",i,"additional words; stabilizer mass",mass)
print("delta interval",delta,delta+1-mass)
if mass==1:
    print("ALL (order,N,F):",sorted(known))
    print("EXACT DELTA",delta,"EXCESS",delta-R(89,325),
          "DERANGEMENTS",delta*size*8386560)
```
