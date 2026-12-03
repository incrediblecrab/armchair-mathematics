```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from scipy.optimize import linprog

# Lower size cutoff in the unrestricted roots. Select one member for every
# trace r on the exceptional S. Each of the five outside coordinates is
# now a 16-bit Boolean function of r. No symmetry of B is assumed.
fs = np.arange(65536, dtype=np.int64)
bit = ((fs[:,None] >> np.arange(16)) & 1).astype(np.int8)
w = (252,224,189,144,42)  # discard the nonnegative represented-four bonus
base = sum(comb(4,k)*w[k] for k in range(5))
unary = np.zeros(len(fs),dtype=np.int64)
for s in range(15+1):
    if s.bit_count() >= 4: continue
    sh = np.ones(len(fs),dtype=bool)
    for t in range(16):
        if t & ~s: continue
        v = bit[:,[r for r in range(16) if r&s==t]]
        sh &= (v.min(axis=1)==0) & (v.max(axis=1)==1)
    unary += w[1+s.bit_count()]*sh

# On any maximal chain in 2^S, the five outside row patterns must block
# all ten forward inclusions. Bottom != 11111 and top != 00000 because
# neither S nor its complement is a member. Enumerate the five column
# words as a multiset; their order is immaterial for this chain constraint.
C = np.array(list(combinations_with_replacement(range(32),5)),dtype=np.uint8)
assert len(C)==comb(36,5)
good = ((C&1)==0).any(axis=1) & ((C&16)!=0).any(axis=1)
for u,v in combinations(range(5),2):
    good &= (((C>>u)&1) & (1^((C>>v)&1))).any(axis=1)
C = C[good]
paircost = np.zeros(len(C),dtype=np.int64)
for a,b in combinations(range(5),2):
    x,y = C[:,a],C[:,b]
    paircost += 189*((x&y!=0) & (x&(31^y)!=0) & ((31^x)&y!=0) & ((x|y)!=31))
cm = np.stack([(C==u).sum(axis=1) for u in range(32)],axis=1).astype(np.int16)

chains = []
for pi in permutations(range(4)):
    c = [0]
    for j in pi: c.append(c[-1]|1<<j)
    chains.append(c)
fm = np.zeros((65536,32),dtype=np.int16)
for c in chains:
    u = bit[:,c] @ (1<<np.arange(5))
    fm[fs,u] += 1
assert np.all(fm.sum(1)==24) and np.all(cm.sum(1)==5)
# Identical columns in this LP differ only in their unary cost; keep the
# cheapest. Identify the 24 permutations of S before numerical pricing.
F,inv = np.unique(fm,axis=0,return_inverse=True)
inv = inv.reshape(-1)
cost = np.full(len(F),10**6,dtype=np.int64)
np.minimum.at(cost,inv,unary)
print("fixed-S unary tables, distinct chain signatures, legal chain multisets:",
      len(fs),len(F),len(C),flush=True)

# For ANY prices p[u], a checkable lower bound is
#   base + 5 min_f (unary(f) - avg_chain p[word(f)])
#        + min_C (outside-pair cost(C) + sum_columns p[word]).
# The price terms cancel by averaging; each actually shattered outside
# pair is charged at most once. Optimize prices numerically, then check
# every integer price inequality exactly. p[0]=0 is a harmless gauge.
A1 = np.column_stack((F[:,1:].astype(float)/24,
                      np.ones(len(F)),np.zeros(len(F))))
A2 = np.column_stack((-cm[:,1:].astype(float),
                      np.zeros(len(C)),np.ones(len(C))))
obj = np.r_[np.zeros(31),-5.,-1.]
ac1 = set(np.linspace(0,len(F)-1,min(100,len(F)),dtype=int))
ac2 = set(np.linspace(0,len(C)-1,min(100,len(C)),dtype=int))
pbest = np.zeros(32,dtype=np.int64)
den = 10000
def exact(pr):
    uf = 24*den*unary - fm.astype(np.int64)@pr
    cv = den*paircost + cm.astype(np.int64)@pr
    return Fraction(base) + Fraction(5*int(uf.min()),24*den) + Fraction(int(cv.min()),den)
best = exact(pbest)
for it in range(80):
    i,j = sorted(ac1),sorted(ac2)
    res = linprog(obj,A_ub=np.vstack((A1[i],A2[j])),b_ub=np.r_[cost[i],paircost[j]],
                  bounds=[(-20000,20000)]*31+[(None,None)]*2,method="highs")
    assert res.success,res.message
    v1,v2 = A1@res.x-cost, A2@res.x-paircost
    pr = np.r_[0,np.rint(den*res.x[:31]).astype(np.int64)]
    val = exact(pr)
    if val>best:
        best,pbest = val,pr
    if max(v1.max(),v2.max())<1.e-6: break
    for v,active in [(v1,ac1),(v2,ac2)]:
        ids = np.argsort(v)[-30:]
        active.update(int(i) for i in ids if v[i]>1.e-7)
print("certified lower bound on 252D-42t + 252|B|:",best,
      "failure requires size >=",best//252+1,
      "price denominator and numerators:",den,pbest.tolist(),flush=True)

# Apply the certified prices separately to each of the 19 missing-trace
# roots. For each r matching R on Q cap S, at least one of the designated
# outside columns must differ from its prescribed R bit. Price these
# clauses and the forward-inclusion clauses (averaged within stabilizer
# orbits). Keep the previous chain bound throughout.
uf = 24*den*unary - fm.astype(np.int64)@pbest
cvmin = int((den*paircost + cm.astype(np.int64)@pbest).min())
for a in range(3):
    for i in range(a+1):
        for j in range(5-a):
            k = 4-i-j
            if k<=0: continue
            # Within S, the three cells have sizes i,j,k. Within its
            # complement their sizes are a-i,4-a-j,5-k.
            I,J = (1<<i)-1,((1<<j)-1)<<i
            cells = (I,J,15^(I|J))
            groups = [(g,n) for g,n in enumerate((a-i,4-a-j,5-k)) if n]
            T = len(groups)
            def orbit_key(r,s):
                return tuple(((r&z).bit_count(),(s&z).bit_count()) for z in cells)
            rel = {}
            for r in range(16):
                for s in range(16):
                    if r!=s and r&s==r:
                        rel.setdefault(orbit_key(r,s),[]).append((r,s))
            cols = []
            rhs = []
            for pairs in rel.values():
                z = sum(bit[:,r]*(1-bit[:,s]) for r,s in pairs)
                cols.append([z]*T); rhs.append(len(pairs))
            for z in (bit[:,15],1-bit[:,0]):
                cols.append([z]*T); rhs.append(1)
            bad = {}
            for r in range(16):
                if r&(I|J)==I:
                    bad.setdefault(orbit_key(r,r),[]).append(r)
            zero = np.zeros(len(fs),dtype=np.int8)
            for rs in bad.values():
                hits = sum(bit[:,r] for r in rs)
                cols.append([len(rs)-hits if g==0 else hits if g==1 else zero
                             for g,n in groups])
                rhs.append(len(rs))
            mats = [np.ascontiguousarray(np.array([c[g] for c in cols]).T,
                                         dtype=np.int16) for g in range(T)]
            K = len(rhs)
            rhs = np.array(rhs,dtype=np.int64)
            ns = np.array([n for g,n in groups],dtype=np.int64)
            # Work in original cost units numerically; reconstruct the
            # independent per-group minima on ALL 65536 columns exactly.
            b = uf.astype(float)/(24*den)
            matsf = [M.astype(float) for M in mats]
            active = [{0,65535,int(b.argmin())} for _ in groups]
            lower = best
            for it2 in range(40):
                lhs,bb = [],[]
                for g,M in enumerate(matsf):
                    ix = sorted(active[g])
                    E = np.zeros((len(ix),T))
                    E[:,g] = 1
                    lhs.append(np.column_stack((M[ix],E)))
                    bb.append(b[ix])
                res = linprog(-np.r_[rhs,ns],A_ub=np.vstack(lhs),b_ub=np.concatenate(bb),
                              bounds=[(0,2000)]*K+[(None,None)]*T,method="highs")
                assert res.success
                lam = np.maximum(0,np.rint(den*res.x[:K])).astype(np.int64)
                mins = []
                viol = 0.
                for g,(M,Mf) in enumerate(zip(mats,matsf)):
                    mins.append(int((uf-24*(M@lam)).min()))
                    v = Mf@res.x[:K] + res.x[K+g] - b
                    viol = max(viol,float(v.max()))
                    ix = np.argpartition(v,-12)[-12:]
                    active[g].update(int(u) for u in ix if v[u]>1e-7)
                certificate = (Fraction(base)+Fraction(cvmin+int(rhs@lam),den)
                               +Fraction(int(ns@np.array(mins)),24*den))
                lower = max(lower,certificate)
                if viol<1e-6: break
            print("root",(a,i,j),"exact score-plus-size lower bound",lower,
                  "failure needs |B| >=",lower//252+1,flush=True)
```
