```python
from itertools import product, combinations_with_replacement
from collections import defaultdict, Counter
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# In a template a group pair (i,j) means all existing edges point i -> j.
# Balance the remaining edges by path reversals. The final score multiset
# is majorized by that of EVERY completion, not just by nearby completions.
def balance(groups, forced):
    x = [-6]*15
    free = [0]*15
    out = [0]*15
    for v in range(15):
        for u in range(v):
            if u//3 == v//3: continue
            g,h = groups[u],groups[v]
            if (g,h) in forced: a,b = u,v
            elif (h,g) in forced: a,b = v,u
            else:
                a,b = (u,v) if x[u]<=x[v] else (v,u)
                free[a] |= 1<<b
            x[a] += 1
            out[a] |= 1<<b
    while True:
        changed = False
        for a in sorted(range(15), key=x.__getitem__, reverse=True):
            pred = {a:None}
            q = [a]
            for v in q:
                bits = free[v]
                while bits:
                    bit = bits & -bits
                    bits -= bit
                    u = bit.bit_length()-1
                    if u in pred: continue
                    pred[u] = v
                    if x[u]+2 <= x[a]:
                        x[u] += 1
                        x[a] -= 1
                        while u != a:
                            v = pred[u]
                            free[v] ^= 1<<u
                            free[u] |= 1<<v
                            out[v] ^= 1<<u
                            out[u] |= 1<<v
                            u = v
                        changed = True
                        break
                    q.append(u)
                if changed: break
            if changed: break
        if not changed: break
    assert x == [b.bit_count()-6 for b in out]
    # Hinge certificate at integer k: every vertex reachable from x>k by
    # free arcs has x>=k, and the reachable set has zero free arcs leaving.
    for k in range(-5,6):
        U = sum(1<<v for v in range(15) if x[v]>k)
        while True:
            V = U
            for v in range(15):
                if U>>v&1: V |= free[v]
            if V==U: break
            U=V
        assert all(x[v]>=k for v in range(15) if U>>v&1)
    return tuple(sorted(x)), tuple(out)

def templates():
    # A=S\T, B=T\S, I=S intersect T, D=outside for a Hall obstruction.
    # |I|=|D|+1, and I is confined to one class. For an ordinary cut,
    # I=empty; we include both actual zero-cuts and relaxed two-cuts.
    for name,i,d in [('H',1,0),('H',2,1),('H',3,2),('Z',0,0),('D',0,2)]:
        row = lambda cap: [(a,cap-a-e,e) for e in range(min(cap,d)+1)
                                          for a in range(cap-e+1)]
        for f in row(3-i):
            for rest in combinations_with_replacement(row(3),4):
                rows = (f,)+rest
                if sum(t[2] for t in rows)!=d: continue
                A,B = (sum(t[j] for t in rows) for j in (0,1))
                if A>B or (not i and not A): continue
                if not i and f>rest[0]: continue
                groups = sum(([0]*a+[1]*b+[3]*e+([2]*i if j==0 else [])
                              for j,(a,b,e) in enumerate(rows)),[])
                s,out = balance(groups,{(1,0),(1,2),(2,0)})
                yield name,s,out

families = defaultdict(dict)
for kind,s,out in templates():
    families[kind][s] = out
    rev = tuple(-x for x in s[::-1])
    families[kind][rev] = tuple(sum(1<<v for v in range(15) if out[v]>>u&1)
                                 for u in range(15))
def minima(ss):
    vals = np.array(sorted(ss), dtype=np.int16)
    cs = vals.cumsum(axis=1)
    return [s for s,g in zip(vals,cs) if not np.any(
        np.all(cs>=g,axis=1) & np.any(cs>g,axis=1))]
mins = {k:minima(v) for k,v in families.items()}
print("template distinct minimal-completion signed profiles; undominated counts:",
      {k:(len(families[k]),len(ms)) for k,ms in mins.items()})

# Enumerate all signed score multisets, with zero sum and 15 entries exactly.
parts = defaultdict(list)
for n in range(15):
    for p in combinations_with_replacement(range(1,7),n):
        parts[sum(p)].append(p)
S = np.array([tuple(-x for x in a[::-1])+(0,)*(15-len(a)-len(b))+b
              for ps in parts.values() for a in ps for b in ps
              if len(a)+len(b)<=15 and a<=b],dtype=np.int8)
cs = S.cumsum(axis=1,dtype=np.int16)
def dominates(k):
    ok = np.zeros(len(S),dtype=bool)
    for s in mins[k]: ok |= (cs<=s.cumsum()).all(axis=1)
    return ok
hall,cut = dominates('H'),dominates('D')
def end(t): return (t*(15-t)-6*min(t,15-t,5)+1)//2
pair = np.zeros(len(S),dtype=bool)
for t in range(3,13):
    for u in range(3,16-t):
        if 15-t-u not in (1,2):
            pair |= (-cs[:,t-1]>=end(t)) & (-cs[:,14-u]>=end(u))
keep = (hall | (cut & pair)) & (np.abs(S).max(axis=1)>=3)
def hist(s): return tuple(sum(abs(x)==j for x in s) for j in range(7))
def histrows(M):
    return np.stack([(np.abs(M)==j).sum(axis=1) for j in range(7)],axis=1)
H = np.unique(histrows(S[keep]),axis=0)
seed = np.array([0,1,4,11,17,35,34])
old = seed.copy(); old[4]=22
cost,ocost = H@seed,H@old
print("signed modulo reversal",len(S),"potential failures",keep.sum(),
      "abs histograms",len(H),"subseed old/new",sum((cost<40)&(ocost<40)),
      sum((cost<40)&(ocost>=40)))
for s in S[keep & (np.abs(S)@np.zeros(15,dtype=int)==0)] if False else S[keep]:
    if sum(seed[abs(s)])<40 and sum(old[abs(s)])>=40:
        print("new unresolved",tuple(map(int,s)), "Hall?",any(
            (s.cumsum()<=m.cumsum()).all() for m in mins['H']))

real = np.array(sorted({hist(s) for k in ('H','Z') for s in families[k]}))
def rootrows(r):
    ps = [[comb(a,j)*comb(r-a,3-j) for j in range(4)] for a in range(r+1)]
    conv = lambda p,q: [sum(p[j]*q[k-j] for j in range(max(0,k+1-len(q)),min(len(p),k+1)))
                         for k in range(len(p)+len(q)-1)]
    pp = {(a,b):conv(ps[a],ps[b]) for a in range(r+1) for b in range(a,r+1)}
    for a in range(r//2+1):
        for b in range(a,r+1):
            for c in range(max(b,r-a-b),(2*r-a-b)//2+1):
                e = 2*r-a-b-c
                q = conv(pp[a,b],pp[c,e])
                yield (q[6],)+tuple(q[6-j]+q[6+j] for j in range(1,7))
for R in (12,20,32,52):
    roots = np.vstack([np.asarray(list(rootrows(r)),dtype=float)*(15/comb(r,3)**4)
                       for r in sorted({12,R})])
    for name,F in [('outer failures',H),('actual failures',real)]:
        # Separate root and histogram inequalities, to avoid a giant simplex.
        A = [np.r_[-F[0],0],np.r_[roots[0],-1]]
        B = [-40,0]
        for it in range(160):
            z = linprog([0]*7+[1],A_ub=A,b_ub=B,bounds=(0,None),method='highs')
            assert z.success,z.message
            w,m = z.x[:7],z.x[7]
            fc = F@w; rc = roots@w
            if min(fc)>=40-1e-7 and max(rc)<=m+1e-7: break
            if min(fc)<40-1e-7: A.append(np.r_[-F[fc.argmin()],0]); B.append(-40)
            if max(rc)>m+1e-7: A.append(np.r_[roots[rc.argmax()],-1]); B.append(0)
        print("exploratory LP",R,name,"w",[str(Fraction(float(x)).limit_denominator(10000)) for x in w],
              "maxmean",m,"iters",it,"tight histograms",sum(abs(fc-40)<1e-7))
```
