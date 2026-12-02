```python
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.matrices.normalforms import hermite_normal_form
from collections import Counter
from fractions import Fraction as R
from math import gcd, lcm
from time import monotonic

start = monotonic()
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
    rows = (m ^ E).copy()
    piv = []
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

words = '''
1221110101121010220202021220120000000212
222021220000101111
2202211222210100202121101221011002212110120
220200012200212102202201101
020002201100222121
12020101102222220122
22121120020200201110200021001202002222102200
021102222002200200111
120212002202200001
221200011011110102
012010011122111122120220220112012122212202
2200222211012211120
200200211201001201112222
0021101201120011220
001101001112102102
010110001220002201
011111212122102001
2110122001222220020
1022210200000100121101211212211
2112202011210221121
022111012000202001
220001010200000100
010101211101120001
122111021111011220
120211211200110010
221010212221101211
220101122120021102
1010121211212210122220
222220010210112210
12101021202021002112
'''.split()
reps = {}
for w in words:
    p = idp; m = E
    for k in map(int,w): p = pg[k][p]; m = (mg[k]@m)&1
    n = lcm(*map(len,cycles(p)))
    a = idp; b = E
    for d in range(1,n+1):
        a = p[a]; b = (m@b)&1
        if n%d: continue
        sig = tuple(sorted(Counter(map(len,cycles(a))).items()))
        F = fixed(b)
        key = (n//d,sig,F)
        reps.setdefault(key,(a,w,d))
print("Distinct rational-class witnesses:",len(reps),flush=True)

# For each cyclic subgroup compute its normalizer in the faithful 276-action.
# A transporter h from p to q satisfies h[p[x]] = q[h[x]].
def normalizer(p,n):
    if n == 1: return size
    cs = cycles(p)
    lens = np.zeros(276,dtype=np.int32)
    for c in cs: lens[c] = len(c)
    small = [c for c in cs if len(c)==1]
    rest = sorted((c for c in cs if len(c)>1),key=len,reverse=True)
    seq = (small+rest if len(small)<=4 else rest+small)
    requested = [x for c in seq for x in c][:9]
    base,sg = H.schreier_sims_incremental(base=requested)
    arr = [np.array(s.array_form,dtype=np.int32) for s in sg if not s.is_identity]
    levels=[]
    for x in base:
        if not arr: break
        tr = {x:idp}; queue = [x]
        for y in queue:
            for t in arr:
                z = int(t[y])
                if z not in tr:
                    tr[z] = t[tr[y]]; queue.append(z)
        arr = [s for s in arr if s[x]==x]
        if len(tr)==1: continue
        fix = np.flatnonzero(np.logical_and.reduce([s==idp for s in arr])) if arr else idp
        active = np.zeros(276,dtype=bool); active[fix] = True
        edges = fix[active[p[fix]]]
        levels.append((x,tr,fix,edges))
    assert np.prod([len(t) for _,t,_,_ in levels],dtype=object)==size
    def accept(h,q,fix,edges):
        return (np.array_equal(lens[h[fix]],lens[fix]) and
                np.array_equal(h[p[edges]],q[h[edges]]))
    def witness(i,h,q):
        if i==len(levels): return h
        x,tr,fix,edges = levels[i]
        for y,t in tr.items():
            if lens[h[y]]!=lens[x]: continue
            k = h[t]
            if accept(k,q,fix,edges):
                z = witness(i+1,k,q)
                if z is not None: return z
        return None
    def orbit(x,gs):
        seen={x}; queue=[x]
        for y in queue:
            for s in gs:
                z=int(s[y])
                if z not in seen: seen.add(z); queue.append(z)
        return seen
    # Build generators for the centralizer bottom-up, so one transporter
    # settles a whole orbit rather than requiring enumeration of the subgroup.
    K=[]; C=1
    for i in reversed(range(len(levels))):
        x,tr,fix,edges=levels[i]
        yes={x}; no={y for y in tr if lens[y]!=lens[x]}
        for y,t in tr.items():
            if y in yes or y in no: continue
            a = witness(i+1,t,p) if accept(t,p,fix,edges) else None
            if a is None:
                no.update(orbit(y,K))
            else:
                K.append(a); yes=orbit(x,K)
        C*=len(yes)
    power=idp
    autos=0
    for k in range(1,n):
        power=p[power]
        if gcd(n,k)==1 and (k==1 or witness(0,idp,power) is not None):
            autos+=1
    assert size%(C*autos)==0
    return C*autos

mass=R(0); delta=R(0)
for (n,sig,F),(p,w,d) in sorted(reps.items(),reverse=True):
    N=normalizer(p,n)
    packet=R(sum(gcd(i,n)==1 for i in range(1,n+1)),N)
    mass+=packet
    # Incidence gives delta = E_{h in H}[1-1/F(h)].
    delta+=packet*(1-R(1,F))
    print("order",n,"word",w,"power",d,"N",N,"F",F,
          "mass so far",mass,"delta lower bound",delta,
          "secs",round(monotonic()-start,1),flush=True)
assert mass<=1
print("delta interval",delta,delta+1-mass,"threshold",R(89,325))
if mass==1:
    print("EXACT",delta,"excess",delta-R(89,325),
          "derangements",delta*size*8386560)
```
