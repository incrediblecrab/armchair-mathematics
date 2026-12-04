```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
import random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# Rebuild the first run's bank. Test many gluings at once by seeking a
# common rational seam law, conditioned on which antipodal chords occur.
rng = random.Random(603172)
C = tuple((i,(i+1)%6) for i in range(6))
T = tuple(s for s in range(64) if all(not (s>>u & s>>v & 1) for u,v in C))
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b
def adj(n,E):
    a = [0]*n
    for u,v in E:
        a[u] |= 1<<v
        a[v] |= 1<<u
    return a
def step(a,s):
    z = 0
    for v in bits(s):
        z |= a[v]
    return z
def walks(a,v,k):
    W = [1<<v]
    for _ in range(k):
        W.append(step(a,W[-1]))
    return W
def disk(cap,style):
    n,E,faces = 6,list(C),[tuple(range(6))]
    while True:
        a = adj(n,E)
        W = [walks(a,v,4) for v in range(n)]
        moves,weights = [],[]
        for h,f in enumerate(faces):
            for i,j in combinations(range(len(f)),2):
                u,v = f[i],f[j]
                for d in range(1,min(4,cap-n+1)+1):
                    if d==1 and a[u]>>v&1 or W[u][5-d]>>v&1:
                        continue
                    x,y = j-i+d,len(f)-j+i+d
                    wt = (1+style*((x==7)+(y==7)))*(3 if d==1 else 1)
                    if min(j-i,len(f)-j+i)==1:
                        wt *= 0.08
                    moves.append((h,i,j,d))
                    weights.append(wt)
        if not moves:
            break
        h,i,j,d = rng.choices(moves,weights)[0]
        f = faces.pop(h)
        m = tuple(range(n,n+d-1))
        path = (f[i],)+m+(f[j],)
        E.extend(zip(path,path[1:]))
        faces.extend((f[i:j+1]+m[::-1], f[j:]+f[:i+1]+m))
        n += d-1
    assert all(not walks(a,v,5)[5]>>v&1 for v in range(n))
    return n,tuple(sorted(tuple(sorted(e)) for e in E))

bank = [(7,C+((0,6),(2,6),(4,6)))]
seen = set(bank)
while len(bank)<144:
    D = disk(rng.choice((12,14,16,18,18,18)),rng.choice((0,2,12)))
    if D not in seen:
        bank.append(D)
        seen.add(D)

def rat(x):
    return F(float(x)).limit_denominator(10**7)
def integerize(w):
    d = lcm(*(x.denominator for x in w))
    a = [int(x*d) for x in w]
    g = gcd(*a)
    assert g>0
    return [x//g for x in a]

class Oracle:
    def __init__(self,D):
        n,E = D
        a = adj(n,E)
        self.chord = sum(1<<v for v in range(3) if a[v]>>(v+3)&1)
        self.four = sum(1<<v for v in range(3) if walks(a,v,4)[4]>>(v+3)&1)
        assert self.chord.bit_count()<=1 and not self.chord&self.four
        ints = ((1<<n)-1)^63
        sets = [(0,0)]
        for v in range(6,n):
            sets += [(s|1<<v,dom|a[v]|1<<v) for s,dom in sets if not dom>>v&1]
        cols = []
        for i,t in enumerate(T):
            nt = step(a,t)
            if nt&t:
                continue
            avail = ints&~nt
            cols.extend((i,s>>6) for s,dom in sets if not s&~avail and not avail&~dom)
        self.d,self.cols = n-6,cols
        self.vs = [tuple(bits(s)) for _,s in cols]
        m = len(cols)
        M = np.zeros((len(T)+self.d,m+1),dtype=np.int8)
        for j,(i,s) in enumerate(cols):
            M[i,j] = 1
            for v in self.vs[j]:
                M[len(T)+v,j] = -1
        M[len(T):,-1] = 1
        self.M = csr_matrix(M)
        self.c = np.r_[np.zeros(m),-1.]
    def test(self,z):
        # z assigns unnormalized mass to each local trace. Maximize the
        # minimum interior coverage, under a separate mass cap for every trace.
        assert all(not z[i] for i,t in enumerate(T)
                   if any(t&(9<<v)==9<<v for v in bits(self.chord)))
        b = np.r_[[float(x) for x in z],np.zeros(self.d)]
        r = linprog(self.c,A_ub=self.M,b_ub=b,method='highs-ds')
        assert r.success,r.message
        if r.x[-1]>=1-1e-8:
            support = [(int(j),rat(r.x[j])) for j in np.flatnonzero(r.x[:-1]>0)]
            mass = [F(0)]*len(T)
            for j,x in support:
                assert x>=0
                mass[self.cols[j][0]] += x
            scale = [min(F(1),v/m) if m else F(1) for m,v in zip(mass,z)]
            cov = [F(0)]*self.d
            for j,x in support:
                y = x*scale[self.cols[j][0]]
                for v in self.vs[j]:
                    cov[v] += y
            if min(cov)>=1:
                return None  # Any unused mass is filled by the bare trace.
        w = integerize([max(F(0),rat(-x)) for x in r.ineqlin.marginals[len(T):]])
        H = [0]*len(T)
        for (i,s),verts in zip(self.cols,self.vs):
            H[i] = max(H[i],sum(w[v] for v in verts))
        assert sum(x*h for x,h in zip(z,H))<sum(w), (z,r.x[-1],w,H)
        return H,sum(w)

O = list(map(Oracle,bank))
perms = [tuple((h+sg*v)%6 for v in range(6)) for sg in (1,-1) for h in range(6)]
def permask(p,t):
    return sum(1<<p[v] for v in bits(t))
def pairs(p,t):
    return sum(1<<(p[v]%3) for v in bits(t))

def group(S):
    # S is the union of possible antipodal chords, in coordinates on the
    # glued graph. No disk with a length-four walk across a chord is included.
    # Average over symmetries preserving S; variables are masses PER trace.
    stabilizer = [p for p in perms if pairs(p,S)==S]
    orbit = {t:min(permask(p,t) for p in stabilizer) for t in T
             if not any(t&(9<<v)==9<<v for v in bits(S))}
    reps = sorted(set(orbit.values()))
    orbit = {t:reps.index(a) for t,a in orbit.items()}
    J = len(reps)
    c = [sum(i==j for i in orbit.values()) for j in range(J)]
    jobs = []
    for k,o in enumerate(O):
        signatures = set()
        for p in perms:
            if pairs(p,o.chord)&~S or pairs(p,o.four)&S:
                continue
            key = tuple(orbit.get(permask(p,t),-1) for t in T)
            signatures.add(key)
        jobs.extend((k,key) for key in sorted(signatures))
    cuts = {}
    def add(row,b):
        g = gcd(*row,b)
        key = tuple(x//g for x in row)
        cuts[key] = max(cuts.get(key,0),b//g)
    for v in range(6):
        add([sum(t>>v&1 for t,i in orbit.items() if i==j) for j in range(J)],1)
    nchecks = 0
    for it in range(100):
        rows = list(cuts)
        rhs = [cuts[row] for row in rows]
        r = linprog(c,A_ub=-np.array(rows,dtype=float),b_ub=-np.array(rhs,dtype=float),
                    method='highs-ds')
        assert r.success,r.message
        z = [rat(x) for x in r.x]
        assert min(z)>=0
        assert all(sum(x*y for x,y in zip(row,z))>=b for row,b in zip(rows,rhs))
        cost = sum(x*y for x,y in zip(c,z))
        # Verify the master optimum too, without relying on HiGHS status.
        dual = [max(F(0),rat(-x)) for x in r.ineqlin.marginals]
        assert all(sum(row[j]*y for row,y in zip(rows,dual))<=c[j] for j in range(J))
        assert sum(b*y for b,y in zip(rhs,dual))==cost
        failed = 0
        for k,key in jobs:
            local = [z[i] if i>=0 else F(0) for i in key]
            ans = O[k].test(local)
            nchecks += 1
            if ans is not None:
                H,b = ans
                row = [0]*J
                for i,h in zip(key,H):
                    if i>=0:
                        row[i] += h
                add(row,b)
                failed += 1
        if not failed:
            law = {t:str(z[i]) for t,i in orbit.items() if z[i]}
            print('chord mask',S,'oriented disk classes',len(jobs),'LP calls',nchecks,
                  'rounds',it+1,'exact simultaneous optimum',cost,
                  'nonzero trace masses',law,flush=True)
            return cost
    raise RuntimeError('master iteration limit')

upper = [group(S) for S in (0,1,3)]
print('certified upper bound for every valid bank gluing:',max(upper))
print('previous attained lower bound for the bank: 12/5')
```
