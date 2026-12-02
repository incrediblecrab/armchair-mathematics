```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
stats, widths = Counter(), Counter()
seen, inners = set(), set()
records = {}

def count(T, F):
    low = F + (0,)*(len(T)-len(F))
    @lru_cache(None)
    def rec(i, prev):
        if i == len(T):
            return 1
        return sum(rec(i+1,a) for a in range(low[i], min(T[i],max(0,prev-1))+1))
    return rec(0,T[0]+1)

def states(T, F):
    h,w = len(T),T[0]
    low = F + (0,)*(h-len(F))
    def rows(i, prev, pre):
        if i == h:
            yield pre
        else:
            for a in range(low[i],min(T[i],max(0,prev-1))+1):
                yield from rows(i+1,a,pre+(a,))
    R = np.asarray(list(rows(0,w+1,())),dtype=np.int16)
    bits = np.array([0]+[1<<i for i in range(w)],dtype=np.int64)
    keys = bits[R].sum(axis=1)
    assert np.all(keys[:-1]<keys[1:])
    return R,keys,bits,low

def edges(R, keys, bits, low, first):
    E = []
    for i in range(first,len(low)):
        a = R[:,i]
        tail = R[:,i+1] if i+1<len(low) else 0
        hi = np.flatnonzero((a>low[i]) & ((tail==0) | (tail<a-1)))
        k = keys[hi]-bits[a[hi]]+bits[a[hi]-1]
        lo = keys.searchsorted(k)
        assert np.array_equal(keys[lo],k)
        groups = [(lo[a[hi]==j],hi[a[hi]==j]) for j in np.unique(a[hi])]
        E.append((lo,hi,groups))
    return E

def zeta_column(v,E):
    for _,__,groups in reversed(E):
        for lo,hi in reversed(groups):
            v[lo] += v[hi]

def inverse_column(v,E):
    for lo,hi,_ in E:
        v[lo] -= v[hi]

def actual(C):
    if not any(C):
        return (0,)
    while len(C)>1:
        Q = [C[0]]
        for x in C[1:-1]:
            Q.append(x-Q[-1])
        if Q[-1]!=C[-1]:
            break
        C = Q
    return tuple(C)

def moment(C,p=0,r=0):
    d = len(C)-1+p+r
    return sum(Fraction(c,(d+1)*comb(d,p+j)) for j,c in enumerate(C) if c)

def root_test(C):
    import sympy as sp
    j = next(i for i,c in enumerate(C) if c)
    P = sp.Poly.from_list(C[j:][::-1],sp.Symbol('y'),domain=sp.ZZ)
    eps = sp.Rational(1,8)
    while True:
        roots = [iv for iv,_ in P.intervals(inf=0,eps=eps)]
        if (not roots or (roots[0][0]>0 and
                all(a[1]<b[0] for a,b in zip(roots,roots[1:])))):
            break
        eps /= 4
    left = sp.Integer(0)
    for lo,hi in roots+[(None,None)]:
        y = left+1 if lo is None else (left+lo)/2
        if P.eval(y)<0:
            return Fraction(int(y.p),int(y.p+y.q))
        left = hi
    return None

def batch(T,F,seed=None):
    R,keys,bits,low = states(T,F)
    w,h,N = T[0],len(T),len(R)
    mmax = sum(T)-sum(F)
    cut = int(R[:,0].searchsorted(w))
    A = edges(R[:cut],keys[:cut],bits,low,0)
    B = edges(R[cut:],keys[cut:],bits,low,1)
    dest = bits[np.minimum(R[cut:],w-1-np.arange(h))].sum(axis=1)
    proj = keys[:cut].searchsorted(dest)
    assert np.array_equal(keys[proj],dest)

    # Pack sum (-y)^k A^(-k) D B^k e_T at y=q. Run backwards in k
    # to obtain every lower endpoint without storing the sequence of columns.
    nb = (int(N*(8*(mmax+1))**(mmax+2)).bit_length()+8)//8
    s,q = 8*nb,1<<(8*nb)
    b = np.zeros(N-cut,dtype=object)
    b[-1] = 1
    for _ in range(mmax-1):
        zeta_column(b,B)
    v = np.zeros(cut,dtype=object)
    for k in range(mmax-1,-1,-1):
        if k!=mmax-1:
            inverse_column(v,A)
            v = -(v<<s)
        np.add.at(v,proj,b)
        if k:
            inverse_column(b,B)
    assert b[-1]==1 and np.count_nonzero(b)==1

    pars,cache = {},{}
    for t,rr in enumerate(R[:cut]):
        if seed is not None and t!=0:
            continue
        if rr[h-2]!=0:  # Retain at least two cells on the main diagonal.
            continue
        M = tuple(int(a) for a in rr if a)
        if any(a>=b for a,b in zip(M,T)) or any(a>b for a,b in zip(M,T[1:])):
            continue
        key = T,int(keys[t])
        if seed is None and key in seen:
            continue
        m = sum(T)-sum(M)
        if m not in pars:
            mask = (1<<(s*m))-1
            pars[m] = mask,(mask//(q-1))*(q//2),pow(q+1,m,mask+1)
        mask,bias,mult = pars[m]
        packed = (((int(v[t]) & mask)*mult)+bias)&mask
        ck = m,packed
        if ck not in cache:
            raw = packed.to_bytes(m*nb,'little')
            cache[ck] = actual([int.from_bytes(raw[i:i+nb],'little')-q//2
                                for i in range(0,len(raw),nb)])
        C = cache[ck]
        nz = tuple((j,c) for j,c in enumerate(C) if c)
        if seed is not None:
            assert (len(C)-1,nz)==seed
            print("column sweep seed OK",T,M,flush=True)
            return
        seen.add(key)
        inners.add(M)
        widths[w] += 1
        stats["actual_degree_entries"] += len(C)
        stats["nonzero_entries"] += len(nz)
        stats["fourth_outer_part_above_8"] += int(T[3]>8)
        if min(C)<0:
            stats["negative_actual_basis"] += 1
            x = root_test(C)
            if x is not None:
                print("NEGATIVE",T,M,"d",len(C)-1,"nonzeros",nz,"x",x,
                      "K(x)",sum(c*x**j*(1-x)**(len(C)-1-j) for j,c in nz),flush=True)
                return True
        elif nz:
            stats["positive_on_open_interval"] += 1
        else:
            stats["zero_kernels"] += 1
        for label,metric in (("degree",len(C)-1),("cells",m),("support",len(nz))):
            if label not in records or metric>records[label][0]:
                records[label] = metric,(T,M,m,len(C)-1,nz,moment(C))
    if seed is not None:
        raise AssertionError("seed not visited")
    stats["envelopes"] += 1

seeds = [((9,8,7,6,5,3,1),(5,3,1),(16,tuple(enumerate((1,9,36,192,16,2),5)))),
         ((16,15,14,8,6,5,3,1),(9,8,7),(21,tuple(enumerate((50,12,2),12))))]
for T,M,cert in seeds:
    batch(T,M,cert)

def attach(T,M,p,r):
    w = T[0]+p
    return tuple(range(w+r,w-1,-1))+T[1:],tuple(range(w+r-1,w-1,-1))+M

def direct(T,M):
    R,keys,bits,low = states(T,M)
    E = edges(R,keys,bits,low,0)
    a = np.zeros(len(R),dtype=object)
    a[-1] = 1
    cs = []
    for _ in range(sum(T)-sum(M)):
        old = a.copy()
        zeta_column(a,E)
        a -= old
        cs.append(int(a[0]))
    assert cs[0]==1 and cs[-1]>0
    return sum(Fraction((-1)**i*c,i+1) for i,c in enumerate(cs)),len(R)

T0,M0 = (22,21,20,8,6,5,3,1),(15,14,7,3,1)
C0 = (0,)*16+(1,7,42,12,2)+(0,)*7
for p,r in ((1,3),(3,1)):
    L,M = attach(T0,M0,p,r)
    val,N = direct(L,M)
    print("asymmetric strict-chain check",p,r,L,M,"ideals",N,"L",val,flush=True)
    assert val==moment(C0,p,r)

def family(w,f,phase):
    u = max(3,(w-5)//2)
    t = max(7,w//2)
    if f==0:
        S = ((w,w-1,w-2,w-3,w-4,u+1,u-1,2,1) if phase%2==0 else
             (w,w-1,w-2,w-4,w-5,u+1,u,3,1))
        F = (w-4,w-6,w-8)
    else:
        S = ((w,w-1,w-2,t+1,t-1,t-3,4,2,1) if phase%2==0 else
             (w,w-1,w-3,t,t-1,t-4,3,1))
        F = (w-7,w-8,min(t,w-9))
    T = tuple(sorted(set(S),reverse=True))
    if phase>=2:
        F = (F[0]+1,F[1])+F[2:]+((2,1) if F[-1]>2 else ())
        T = tuple(sorted(set(T)|{5},reverse=True))
    return T,F

def fit(T,F,cap):
    # Raise the lower envelope only as needed; all retained inner
    # partitions above it are tested, not just random point edits.
    h = len(T)
    V = F+(0,)*(h-len(F))
    while count(T,V)>cap:
        opts = []
        for i in range(h-2):
            a = V[i]+1
            if (i and V[i-1]<=a) or a>min(T[i]-1,T[i+1]):
                continue
            U = V[:i]+(a,)+V[i+1:]
            opts.append((count(T,U),U))
        if not opts:
            return None
        V = min(opts)[1]
    return tuple(a for a in V if a)

stop = False
for phase in range(4):
    for w in (24,11,18,14,21,16,23,12,19,15,22,13,20,17):
        for f in (0,1):
            if monotonic()-start>245:
                stop = True
                break
            T,F = family(w,f,phase)
            F = fit(T,F,18000 if phase<2 else 30000)
            if F is not None and batch(T,F):
                stop = True
                break
        if stop:
            break
    if stop:
        break
print("distinct",len(seen),"distinct inner partitions",len(inners),"widths",sorted(widths.items()))
print("counts",dict(stats))
print("records: outer, inner, cells, actual degree, nonzero actual basis, unweighted integral")
for label,(_,data) in records.items():
    print(label,data)
```
