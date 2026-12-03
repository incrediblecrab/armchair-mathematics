```python
import itertools, math
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Probe exact 1/16-grid points rather than inflated upper endpoints to
# distinguish subdivision loss from weaknesses intrinsic to the margin test.
# Use the best forbidden Fourier shift by LP, with additional singleton
# shifts exploiting granularity. For a contributing i, D_i f is integer
# valued of degree <= d_i-1, where d_i is the largest allowed size through i.
# Its {0,1}-multilinear coefficients are integers, so E D_i f >= 2^(1-d_i).
D,n,N = 16,7,128
I = np.arange(N)
bits = (I[:,None]>>np.arange(n))&1
wt = bits.sum(1)
X = 1-2*bits[:64]
W = 1-2*((bits@bits[:64].T)&1)
odd = wt%2==1
stats,groups,examples = Counter(),defaultdict(list),{}
it=itertools.combinations_with_replacement(range(1,D+1),n)
while True:
    batch=list(itertools.islice(it,1024))
    if not batch: break
    H=np.array(batch)
    F=H**2@bits.T>D**2
    raw=np.abs(H@X.T).sum(1)<=64*D
    cubic=F[:,wt>=4].all(1)
    stats['raw margin']+=int(raw.sum())
    stats['cubic']+=int((~raw&cubic).sum())
    keys=np.packbits(F,axis=1)
    for r in np.flatnonzero(~raw&~cubic):
        groups[keys[r].tobytes()].append(batch[r])
print("LP candidate points and families:",sum(map(len,groups.values())),len(groups))

def rat(v):
    fr=[Fraction(float(x)).limit_denominator(16384) for x in v]
    den=math.lcm(*(x.denominator for x in fr))
    if den>2**32:
        den=2**24
        return np.rint(v*den).astype(np.int64),den
    return np.array([int(x*den) for x in fr],dtype=np.int64),den

Aub=np.c_[-X.T,-np.eye(n)]
top=[]
for key,hs in groups.items():
    F=np.unpackbits(np.frombuffer(key,dtype=np.uint8)).astype(bool)
    U=bits[~F]
    d=(U*wt[~F,None]).max(0)
    if min(d)==1:
        stats['isolated contributing bit impossible']+=len(hs)
        continue
    E=W[F&odd]
    m=2**(7-d)  # 64 * min singleton
    Aeq=np.c_[E,np.zeros((len(E),n))]
    eqrhs=np.zeros(len(E))
    # Work backwards: if a tested upper endpoint closes, so do all
    # dominated points with this forbidden family, by sign alignment.
    live=np.array(hs)
    while len(live):
        h=live[-1]
        L=X@h
        # z is the odd part on an antipodal half-cube. Penalized slacks
        # keep the LP feasible; we only use the multipliers as proposals.
        res=linprog(np.r_[-L,np.full(n,128)],A_ub=Aub,b_ub=-m,
                    A_eq=Aeq,b_eq=eqrhs,
                    bounds=[(-1,1)]*64+[(0,None)]*n,method="highs")
        assert res.success
        v,den=rat(np.r_[res.eqlin.marginals,-res.ineqlin.marginals])
        lam,mu=v[:len(E)],np.maximum(v[len(E):],0)
        R=L*den+lam@E+X@mu
        b=int(abs(R).sum()-mu@m)-64*den*D
        if b<=0:
            # Even allowing h' above h, the L1 triangle inequality for
            # positive increments and singleton sign alignment suffice.
            dom=64*den*np.maximum(live-h,0).sum(1)<=-b
            stats['exact shifted margin']+=int(dom.sum())
            live=live[~dom]
            continue
        z,dz=rat(res.x[:64])
        valid=(np.abs(z).max()<=dz and np.all(E@z==0)
               and np.all(z@X>=dz*m) and int(z@L)>64*D*dz)
        if valid:
            score=int(z@L)/(64*D*dz)
            name="verified fractional obstruction"
            ex=(h.tolist(),score,d.tolist(),dz,(z@X).tolist())
            if not top or score>top[0]:
                top=[score,ex]
            # This primal point certifies failure of every shifted L1
            # bound with these granularity lower bounds, at other points too.
            bad=live@(z@X)>64*D*dz
            stats[name]+=int(bad.sum())
            examples.setdefault(name,ex)
            live=live[~bad]
        else:
            stats['undecided LP rounding or soft slack']+=1
            examples.setdefault('undecided',(h.tolist(),b,den))
            live=live[:-1]
assert sum(stats.values())==math.comb(D+n-1,n)
print(stats)
print("examples",examples,"worst directly computed",top)
```
