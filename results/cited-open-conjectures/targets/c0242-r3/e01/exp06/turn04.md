```python
from itertools import combinations, product
from collections import Counter
from math import comb
from time import monotonic
import numpy as np

# All offsets at once on the aligned-flat branch. Write B=2^s, u=B*U,
# n=B*(U+T)-2. Divide each signed binomial on the left by (-1)^u C(n,u).
# Its value W_d is (d+1) prod_{j=1}^d (1-B*T/(j+1))/(1+B*U/j).
# The two equations are sum W_d=0, sum d*(d+2-B*(T-U))*W_d=0.
K = 16
M = 1 << K
mask = M-1
maxr = 8
start = monotonic()
inv = np.array([pow(j,-1,M) if j&1 else 0 for j in range(M)],dtype=np.int64)
val = np.array([(j&-j).bit_length()-1 if j else K for j in range(M)],dtype=np.int64)

def flats(s):
    for piv in combinations(range(s),3):
        free = [j for j in range(s) if j not in piv]
        rows = []
        for p in piv:
            row = [1<<p]
            for j in free:
                if j<p:
                    row += [h|(1<<j) for h in row]
            rows.append(row)
        reps = [0]
        for j in free:
            reps += [t|(1<<j) for t in reps]
        for basis in product(*rows):
            V = [0]
            for h in basis:
                V += [i^h for i in V]
            for t in reps:
                yield sorted(v^t for v in V)

def prepare(s):
    B = 1<<s
    def coeff(j):
        low = j&-j
        return (B//low)*int(inv[j//low]) & mask
    h = np.arange(2 << maxr,dtype=np.int64)
    num = np.ones((len(h),B),dtype=np.int64)
    den = num.copy()
    p = np.zeros(K,dtype=np.int64)
    p[0] = 1
    q = p.copy()
    W = np.zeros((B,K,K),dtype=np.int64)
    G = W.copy()
    for d in range(B):
        if d:
            b,c = coeff(d+1),coeff(d)
            num[:,d] = num[:,d-1]*((1-b*h)&mask)&mask
            den[:,d] = den[:,d-1]*inv[(1+c*h)&mask]&mask
            p[1:] = (p[1:]-b*p[:-1])&mask
            for j in range(1,K):
                q[j] = (q[j]-c*q[j-1])&mask
        W[d] = ((d+1)*q[:,None]*p[None,:])&mask
        G[d] = d*(d+2)*W[d]
        G[d,1:,:] += B*d*W[d,:-1,:]
        G[d,:,1:] -= B*d*W[d,:,:-1]
        G[d] &= mask
    # Terms of total degree h have valuation >=h: each variable carries a
    # factor 2 except the single factor 1-T at d=B-1, then d+1=B.
    for d in (0,1,B//2,B-1):
        U,T = 2,5
        n,u = B*(U+T)-2,B*U
        ew = int((d+1)*num[T,d]*den[U,d])&mask
        z = (-1)**d*comb(n,u+d)
        from fractions import Fraction
        v = Fraction(z,comb(n,u))
        assert v.denominator&1 and ew==v.numerator*pow(v.denominator,-1,M)&mask
        pu = np.array([pow(U,j,M) for j in range(K)],dtype=np.int64)
        pt = np.array([pow(T,j,M) for j in range(K)],dtype=np.int64)
        assert ew == int(pu@W[d]@pt)&mask
        assert ew*d*(d+2-B*(T-U))&mask == int(pu@G[d]@pt)&mask
    return num,den,W,G

def batch(A,s,tables):
    B = 1<<s
    num,den,W,G = tables
    N = len(A)
    def contents(C):
        rows = C[A].sum(axis=1).reshape(N,-1)&mask
        return val[np.bitwise_or.reduce(rows,axis=1)]
    vf,vg = contents(W),contents(G)
    def evaluate(d,u,t):
        w = ((d+1)*num[t[:,None],d]*den[u[:,None],d])&mask
        return w.sum(axis=1)&mask,(w*d*(d+2-B*(t-u)[:,None])).sum(axis=1)&mask
    ids = np.arange(N,dtype=np.intp)
    U = np.zeros(N,dtype=np.int64)
    T = U.copy()
    status = np.zeros(N,dtype=np.int8)  # 0 = proved impossible
    levels = Counter()
    for r in range(1,maxr+1):
        if not len(ids):
            break
        h = 1<<(r-1)
        ids = np.tile(ids,4)
        U,T = np.concatenate((U,U+h,U,U+h)),np.concatenate((T,T,T+h,T+h))
        d = A[ids]
        f,g = evaluate(d,U,T)
        exactmod = np.unique(ids[(f==0)&(g==0)])
        status[exactmod] = 1  # simultaneous residue mod 65536, not a real certificate
        f1,g1 = evaluate(d,U+2*h,T)
        f2,g2 = evaluate(d,U,T+2*h)
        # Within this cell the first-order Taylor model is exact modulo
        # 2^min(K,2r+content). Test joint solvability of that linear model.
        kf = np.maximum(0,K-2*r-vf[ids])
        kg = np.maximum(0,K-2*r-vg[ids])
        a,b = ((f1-f)<<kf)&mask,((f2-f)<<kf)&mask
        c,d2 = ((g1-g)<<kg)&mask,((g2-g)<<kg)&mask
        x,y = (f<<kf)&mask,(g<<kg)&mask
        minors = (M*M) | ((a|b|c|d2)<<K) | (a*d2-b*c)
        index = minors & -minors
        extra = ((x|y)<<K) | (a*y-c*x) | (b*y-d2*x)
        keep = ((extra&(index-1))==0)&(status[ids]==0)
        ids,U,T = ids[keep],U[keep],T[keep]
        sizes = np.bincount(ids,minlength=N)
        status[sizes>48] = 2  # bounded work; no exclusion claimed
        keep = status[ids]==0
        ids,U,T = ids[keep],U[keep],T[keep]
        levels[r] += len(np.unique(ids))
    status[np.unique(ids)] = 2
    return Counter(map(int,status)),levels

for s in range(3,8):
    tables = prepare(s)
    counts,levels = Counter(),Counter()
    buf = []
    done = True
    for A in flats(s):
        buf.append(A)
        if len(buf)==128:
            c,l = batch(np.array(buf,dtype=np.int64),s,tables)
            counts.update(c); levels.update(l); buf=[]
            if monotonic()-start>235:
                done=False
                break
    if buf:
        c,l=batch(np.array(buf,dtype=np.int64),s,tables)
        counts.update(c); levels.update(l)
    print("s",s,"complete",done,"tested",sum(counts.values()),
          "excluded for ALL offsets/dimensions",counts[0],
          "witness mod 65536",counts[1],"budget-inconclusive",counts[2],
          "unresolved active at successive depths",sorted(levels.items()),flush=True)
    if not done:
        break
```
