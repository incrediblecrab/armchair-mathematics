```python
from itertools import combinations_with_replacement, permutations, islice
from functools import cache, lru_cache
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np

start = monotonic()

@cache
def coverage(M):
    # Table of four cyclic intervals with specified step gcds.
    # True iff their sum fills C_M for EVERY choice of the actual steps.
    full = (1 << M)-1
    def rot(x,k):
        return ((x << k) & full) | (x >> (M-k))
    @lru_cache(120000)
    def add(a,b):
        if a.bit_count()+b.bit_count() > M:
            return full
        if a.bit_count() > b.bit_count():
            a,b = b,a
        z = 0
        while a and z != full:
            bit = a & -a
            z |= rot(b,bit.bit_length()-1)
            a -= bit
        return z
    @cache
    def translate_rep(a):
        return min(rot(a,k) for k in range(M))
    desc = [None,(M,1)] + [(h,w) for h in range(1,M) if M%h==0
                            for w in range(2,M//h+1)]
    idx = {v:i for i,v in enumerate(desc)}
    aps = [(),(1,)]
    for h,w in desc[2:]:
        aps.append(tuple({translate_rep(sum(1 << (j*s%M) for j in range(w)))
                          for s in range(1,M) if gcd(s,M)==h}))
    @cache
    def pair(a,b):
        return {translate_rep(add(u,v)) for u in aps[a] for v in aps[b]}
    tab = np.zeros((len(desc),)*4,dtype=bool)
    for t in combinations_with_replacement(range(1,len(desc)),4):
        a,b,c,d = t
        if all(add(u,v)==full for u in pair(a,b) for v in pair(c,d)):
            for perm in set(permutations(t)):
                tab[perm] = True
    return idx,tab

def experiment(m):
    div = [h for h in range(1,m+1) if m%h==0]
    types = sorted(((a,b,h) for a in range(m+1) for b in range(a+1)
                    for h in (div[:-1] if b else [m])),
                   key=lambda t:(2*m-t[0]-t[1],t))
    L = np.array([a+b for a,b,h in types],dtype=np.int16)
    P = np.array([int(a>0)+int(b>0) for a,b,h in types],dtype=np.int8)
    D = [2*m-int(l) for l in L]
    byD = {}
    for i,d in enumerate(D):
        byD.setdefault(d,[]).append(i)

    # Unlike a common-gcd test, TRY EVERY proper divisor g of m.
    # Write q=g*z and require the four z counts to balance both corner
    # coordinates modulo 3. The sums of q*corner/3 thus vanish mod g
    # after adding the four corners. All q*base-intercepts vanish mod g.
    data = {}
    for g in div[:-1]:
        M = m//g
        idx,tab = coverage(M)
        code = np.zeros((len(types),2*M+1),dtype=np.int16)
        for t,(a,b,h) in enumerate(types):
            e = g//gcd(g,h)
            # j counts points on the shorter fibre. Requiring e|j
            # puts j*delta in g*C_m EVEN WHEN g does not divide h.
            H = gcd(M,e*h//g)
            for z in range((a+b)//g+1):
                q = g*z
                wide = []
                can_freeze = False
                low = max(0,q-a)
                for j in range(low+(-low)%e,min(q,b)+1,e):
                    i = q-j
                    width = i*(a-i)+j*(b-j)
                    if width>=g-1 or j%g==0:
                        can_freeze = True
                    if width>=m-1:
                        wide.append(j)
                if wide:
                    assert wide[-1]-wide[0] == e*(len(wide)-1)
                if can_freeze:
                    w = min(len(wide),M//H)
                    code[t,z] = 1 if w<=1 else idx[H,w]
        data[g] = (M,tab,code)

    @cache
    def plans(g,R):
        M = m//g
        pp = []
        for a in range(R[0],2*M+1,3):
            for b in range(R[1],2*M+1,3):
                for c in range(R[2],2*M+1,3):
                    d = 3*M-a-b-c
                    if 0<=d<=2*M and d%3==R[3]:
                        pp.append((a,b,c,d))
        return sorted(pp,key=lambda z:(sum(z[i]<z[i+1] for i in range(3)),
                                        sum((4*x-3*M)**2 for x in z)))

    def check(sub,z,tab,code):
        return tab[tuple(code[sub[:,i],z[i]] for i in range(4))]

    def allzero(sub):
        for g,(M,tab,code) in data.items():
            if not len(sub): break
            # First try rounding half the population of each corner to
            # counts divisible by 3g, preserving the required total.
            quo,rem = np.divmod(L[sub],6*g)
            rank = (-rem).argsort(axis=1).argsort(axis=1)
            z = 3*(quo+(rank < (M-quo.sum(axis=1))[:,None]))
            sub = sub[~check(sub,z.T,tab,code)]
        for g,(M,tab,code) in data.items():
            if not len(sub): break
            for z in plans(g,(0,0,0,0)):
                sub = sub[~check(sub,z,tab,code)]
                if not len(sub): break
        return sub

    def other(sub,diag):
        rem = np.arange(len(sub))
        R = tuple(1 if i in (0,diag) else 2 for i in range(4))
        for g,(M,tab,code) in data.items():
            for r in (R,tuple(3-x for x in R)):
                for z in plans(g,r):
                    keep = ~check(sub,z,tab,code)
                    rem,sub = rem[keep],sub[keep]
                    if not len(sub): return rem
        return rem

    def profiles():
        for u,du in enumerate(D):
            if 4*du>2*m+1: break
            for v in range(u,len(D)):
                dv=D[v]
                if du+3*dv>2*m+1: break
                for w in range(v,len(D)):
                    rest=2*m+1-du-dv-D[w]
                    if rest<D[w]: break
                    for t in byD.get(rest,()):
                        if t>=w:
                            yield u,v,w,t

    # A true table entry guarantees a wide pivot: a sum of singletons
    # cannot fill C_M, M>1. Fix local horizontal sums 0 mod g on the
    # other corners and use the pivot to cancel x exactly. The pivot's
    # required local sum is also 0 mod g. Wide corners support those
    # SAME horizontal sums at every wide split. Their free j*delta/g
    # contributions therefore cancel the remaining y target in C_M.
    tally = Counter()
    def count(sub,key):
        if len(sub):
            bins = np.bincount(P[sub].sum(axis=1),minlength=9)
            for p in (6,7,8):
                tally[p,key] += int(bins[p])
    ex = []
    it = profiles()
    complete = True
    while batch:=list(islice(it,32768)):
        ids = np.asarray(batch,dtype=np.int32)
        count(ids,"tested")
        sub = allzero(ids)
        count(sub,"need_diagonals")
        if len(sub):
            failed = np.zeros(len(sub),dtype=bool)
            for diag in (1,2,3):
                rem = other(sub,diag)
                failed[rem] = True
                if len(rem) and len(ex)<2:
                    ex.append((diag,[types[t] for t in sub[rem[0]]]))
            count(sub[failed],"unresolved")
        if monotonic()-start > 247:
            complete = False
            break
    print("m",m,"complete",complete,
          "(packets,annotated profiles,need nonzero residues,unresolved):",
          [(p,*(tally[p,k] for k in ("tested","need_diagonals","unresolved")))
           for p in (6,7,8)],"first unresolved:",ex,flush=True)
    return complete

for m in (9,15,21,25,27):
    if not experiment(m) or monotonic()-start>232:
        break
```
