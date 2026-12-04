```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import factorial, gcd, lcm, prod
import numpy as np
from scipy.optimize import linprog

# Turn 1's hist rebuilt Counter from an already-consumed generator.
# Recompute the incidences, and check BOTH search polynomials by LLPP
# before accepting any numerical result.
E = 2047
def bits(m):
    return [i for i in range(11) if m >> i & 1]
f = (2,0,1,2,1)
v = (1,0,0,0,0)
cols = []
for _ in range(11):
    cols.append(v)
    v = tuple(((v[i-1] if i else 0)-v[4]*f[i]) % 3 for i in range(5))
assert v == cols[0] and len(set(cols)) == 11
def rank(m):
    basis = {}
    for i in bits(m):
        w = list(cols[i])
        for j in range(5):
            if w[j]:
                t = w[j]
                if j not in basis:
                    basis[j] = [t*x % 3 for x in w]
                    break
                w = [(x-t*y)%3 for x,y in zip(w,basis[j])]
    return len(basis)
rk = list(map(rank,range(E+1)))
cl = [m | sum(1<<i for i in bits(E^m) if rk[m|1<<i]==rk[m]) for m in range(E+1)]
fl = [m for m in range(E+1) if m==cl[m]]
by = [[m for m in fl if rk[m]==j] for j in range(6)]
assert list(map(len,by)) == [1,11,55,165,66,1]
def below(x,y):
    return x&y == x
grp = [{m:sum(1<<((k*i+t)%11) for i in bits(m)) for m in fl}
       for k in (1,3,9,5,4) for t in range(11)]
orbs = []
for lev in (2,3,4):
    pool = set(by[lev])
    part = []
    while pool:
        O = {g[min(pool)] for g in grp}
        assert O <= pool
        pool -= O
        part.append(sorted(O))
    orbs += sorted(part,key=lambda O:(len(O),O[0]))
assert list(map(len,orbs)) == [55,55,55,55,11,55]
typ = {m:j for j,O in enumerate(orbs) for m in O}
unit = np.eye(7,dtype=np.int64)
zero = np.zeros(7,dtype=np.int64)
u = {m:(unit[6] if m==E else unit[typ[m]] if m in typ else zero) for m in fl}
def hist(ms):
    h = Counter(typ[m] for m in ms)
    return tuple(h[j] for j in range(6))
trip = [hist(h for h in by[4] if below(orbs[j][0],h)) for j in (1,2,3)]
p = orbs[0][0]
T = [s for s in by[3] if below(p,s)]
tc = hist(T)
hc = Counter((typ[h],hist(s for s in T if below(s,h))) for h in by[4] if below(p,h))
assert len(T)==9 and sum(hc.values())==12
assert all(sum(c)==4 for c in trip) and all(sum(c)==3 for _,c in hc)
print("reps", [bits(O[0]) for O in orbs])
print("pentads above triple:", [c[4:] for c in trip])
print("pair-pentad interval types:", [(j,c[1:4],n) for (j,c),n in sorted(hc.items())])

def C(x,k):
    y = 1
    for i in range(k):
        y = y*(x-i)
    return y//factorial(k)

def evaluate(R,a,vol=False):
    x = R.T
    def dot(c):
        return sum(n*x[j] for j,n in enumerate(c) if n)
    if vol:
        res = a**4 - sum(len(orbs[j])*x[j]**4 for j in (4,5))
    else:
        res = C(a-1,4) - sum(len(orbs[j])*C(x[j],4) for j in (4,5))
    for j,ct in enumerate(trip,1):
        c, d = x[j], a-dot(ct)
        if vol:
            res -= 55*(4*c**3*d+9*c**4)
        else:
            res += 55*((1-d)*C(c,3)-9*C(c+1,4))
    z, d = x[0], a-dot(tc)
    ms = [(n,x[j]-dot(c)) for (j,c),n in hc.items()]
    if vol:
        res -= 55*(6*z*z*(d*d-sum(n*m*m for n,m in ms))
                   +8*z**3*(8*d-2*sum(n*m for n,m in ms))+48*z**4)
    else:
        for t in range(2,int(z.max())+1):
            chi = C(2-d-8*t,2)-sum(n*C(m+2*t,2) for n,m in ms)
            res -= 55*(z>=t)*(t-1)*chi
    return res

# Independent LLPP/BES calculation, using only joins and ranks.
# S_j = sum n_F h_F^j. Count each product S_i ... S_j against the
# complementary power of alpha by the rank-of-every-subunion rule.
OO = orbs+[[E]]
fs = sum(OO,[])
ft = {m:j for j,O in enumerate(OO) for m in O}
fb = {m:1<<i for i,m in enumerate(fs)}
ob = [sum(fb[m] for m in O) for O in OO]
down = {m:sum(fb[h] for h in fs if below(h,m)) for m in fl}
sat = {t:[down[cl[m]] if rk[m]==t else 0 for m in range(E+1)] for t in (2,3,4)}
s1,s2,s3 = (sat[t] for t in (2,3,4))
def forbidden(xs):
    if not xs: return 0
    if len(xs)==1: return s1[xs[0]]
    if len(xs)==2:
        x,y = xs
        return s1[x]|s1[y]|s2[x|y]
    x,y,z = xs
    return s1[x]|s1[y]|s1[z]|s2[x|y]|s2[x|z]|s2[y|z]|s3[x|y|z]
@lru_cache(None)
def goodcounts(b):
    return tuple(len(O)-(om&b).bit_count() for O,om in zip(OO,ob))
@lru_cache(None)
def finalkeys(js):
    return tuple(tuple(sorted((*js,j))) for j in range(7))
def tensor(pat):
    out = Counter()
    def fill(xs,js,left,w):
        if not left:
            out[tuple(sorted(js))] += w
            return
        b = forbidden(xs)
        if left==(1,):
            for key,n in zip(finalkeys(js),goodcounts(b)):
                if n: out[key] += w*n
            return
        k = left[0]
        for m in fs:
            tt = xs
            bb = b
            for i in range(k):
                if bb&fb[m]: break
                tt = (*tt,m)
                if i+1<k: bb = forbidden(tt)
            else:
                fill(tt,(*js,ft[m]),left[1:],w)
    for j,O in enumerate(OO):
        if rk[O[0]]>pat[0]:
            fill((O[0],)*pat[0],(j,),pat[1:],len(O))
    return out
patterns = [(1,),(2,),(3,),(4,),(1,1),(2,1),(3,1),(2,2),
            (1,1,1),(2,1,1),(1,1,1,1)]
H = {pat:tensor(pat) for pat in patterns}
def llpp(row):
    # z(T)=sum_{F<=T} n_F also at T=E where z(E)=a.
    ns = []
    for j,O in enumerate(OO):
        ns.append(int(row[j])-sum(ns[i]*sum(below(h,O[0]) for h in OO[i])
                                  for i in range(j)))
    mons = {key:prod(ns[j] for j in key) for poly in H.values() for key in poly}
    s = {pat:sum(v*mons[key] for key,v in poly.items()) for pat,poly in H.items()}
    V = s[1,1,1,1]
    q24 = (24-24*s[1,]+12*(s[1,1]-s[2,])
           -4*(s[1,1,1]-3*s[2,1]+2*s[3,])
           +V-6*s[2,1,1]+3*s[2,2]+8*s[3,1]-6*s[4,])
    assert q24%24==0
    return q24//24,V

# Simplex nodes |row|<=4 are unisolvent for degree <=4 in seven variables.
nodes = np.array([np.bincount(I,minlength=8)[:7]
                  for I in combinations_with_replacement(range(8),4)],dtype=np.int64)
assert len(nodes)==330
qs = evaluate(nodes[:,:6],nodes[:,6])
vs = evaluate(nodes[:,:6],nodes[:,6],True)
for row,q,vv in zip(nodes,qs,vs):
    ans = llpp(row)
    assert ans==(q,vv),(row.tolist(),q,vv,ans)
print("LLPP vs blowups: both polynomials agree at all 330 unisolvent nodes",flush=True)

seen, cuts, intervals = set(), set(), []
for P in fl:
    for B in fl:
        gap = rk[B]-rk[P]
        if gap<2 or not below(P,B) or (P,B) in seen: continue
        seen.update((g[P],g[B]) for g in grp)
        gs = [G for G in fl if G!=P and G!=B and below(P,G) and below(G,B)]
        atoms = [G for G in gs if rk[G]==rk[P]+1]
        tot = u[B]-u[P]
        rhs = np.array([u[G]-u[P] for G in gs])
        if gap==2:
            cuts.add(tuple(tot-rhs.sum(axis=0)))
        elif (P,B)!=(0,E):
            A = np.array([[int(below(h,G)) for h in atoms] for G in gs], dtype=int)
            intervals.append((P,B,A,rhs,tot))
intervals.sort(key=lambda iv: iv[2].size)
basecuts, extra = sorted(cuts), []
def separate(row):
    for P,B,A,U,S in intervals:
        b, budget = U@row, int(S@row)
        lp = linprog(np.ones(A.shape[1]),A_ub=-A,b_ub=-b,
                     bounds=(None,None),method="highs-ds")
        assert lp.success,(P,B,lp.message)
        w = [Fraction(float(x)).limit_denominator(100000) for x in lp.x]
        if sum(w)<=budget and all(sum(w[i] for i in np.flatnonzero(ar))>=int(v)
                                  for ar,v in zip(A,b)):
            continue
        y = [Fraction(float(-x)).limit_denominator(100000) for x in lp.ineqlin.marginals]
        assert min(y)>=0 and all(sum(y[i] for i in np.flatnonzero(col))==1 for col in A.T)
        den = lcm(*(v.denominator for v in y))
        cut = den*S - np.array([int(v*den) for v in y],dtype=np.int64)@U
        cut //= gcd(*(abs(int(v)) for v in cut))
        assert cut@row<0,(P,B,row,w,y)
        return cut
    return None

totals = np.zeros(7,dtype=np.int64)
best = (0,1,(0,)*6,1)
print("a: box, Q<0, also V>0, also rank-gap-two, LP-tested, nef negative; Q<0 passing rank-gap-two regardless of V")
for a in range(1,23):
    caps = [a*s//11 for s in (2,3,3,3,5,5)]
    R = np.indices(tuple(n+1 for n in caps),dtype=np.int64).reshape(6,-1).T
    box = len(R)
    R = R[evaluate(R,a)<0]
    neg = len(R)
    mask = evaluate(R,a,True)>0 if neg else np.empty(0,dtype=bool)
    big = int(mask.sum())
    Y = np.column_stack((R,np.full(neg,a,dtype=np.int64)))
    for cut in basecuts:
        keep = Y@cut>=0
        Y,mask = Y[keep],mask[keep]
    coarse_any = len(Y)
    Y = Y[mask]
    coarse = len(Y)
    for cut in extra:
        Y = Y[Y@cut>=0]
    tested = cert = 0
    while len(Y):
        row = Y[0]
        tested += 1
        cut = separate(row)
        if cut is not None:
            extra.append(cut)
            Y = Y[Y@cut>=0]
        else:
            cert += 1
            q,vv = llpp(row)
            assert q==evaluate(row[None,:6],a)[0] and vv==evaluate(row[None,:6],a,True)[0]
            cand = (q,a,tuple(map(int,row[:6])),vv)
            if cand<best:
                best = cand
                print("new minimum:",best,flush=True)
            Y = Y[1:]
    counts = (box,neg,big,coarse,tested,cert,coarse_any)
    totals += counts
    print(a,counts,flush=True)
print("totals",totals.tolist(),"extra cuts",[c.tolist() for c in extra])
print("minimum (Q,a,heights,V)",best)
for row in [(1,2,3,2,6,6,18),(1,2,2,3,4,7,19)]:
    print("turn 1 apparent candidate, corrected LLPP (Q,V):",row,llpp(row))
```
