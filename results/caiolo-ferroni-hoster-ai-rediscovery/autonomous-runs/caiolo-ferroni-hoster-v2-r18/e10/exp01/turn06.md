```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

# Independent rank-six calculation: count all 32 rank-selected flags,
# then use Boolean Mobius inversion and Theorem 4.9, with no Chow recurrence.
Z, L = -1, -2
def dim(u):
    return 0 if u == Z else 2 if u == L else 1

@cache
def spike(s):
    e = [1 << i for i in range(s)]
    cols = e + [v ^ ((1<<s)-1) for v in e]
    spaces = [frozenset([0])]
    seen = set(spaces)
    for W in spaces:
        for c in cols:
            if c not in W:
                U = W.union(w ^ c for w in W)
                if U not in seen:
                    seen.add(U)
                    spaces.append(U)
    keys, rec, types, z = {}, [], [], []
    for W in sorted(spaces,key=len):
        mask = sum(1<<j for j,c in enumerate(cols) if c in W)
        line = (3,6,5)
        ins = [j for j,v in enumerate(line) if v in W]
        u = Z if not ins else ins[0] if len(ins)==1 else L
        bad = tuple(j for j,v in enumerate(line)
                    if any(c not in W and (c^v) in W for c in cols))
        hist = Counter(t for m,t in rec if m&mask==m)
        k = (len(W).bit_length()-1,u,bad,tuple(sorted(hist.items())))
        if k not in keys:
            i = keys[k] = len(types)
            types.append(k[:3])
            z.append(tuple(hist.items()))
        rec.append((mask,keys[k]))
    return types,z

@cache
def setup(s,o):
    types,z = spike(s)
    marked = 6-o
    core = [(0,Z)]+[(b,u) for b in range(1,5)
                     for u in [Z]+list(range(marked+1))+[L]]
    blocks = [[(r-dim(t),lab[t] if t>=0 else t,
                frozenset(lab[i] for i in bad)) for r,t,bad in types]
              for lab in (tuple(range(3)),tuple(range(o))+tuple(range(3,marked)))]
    rk = np.full((len(core),len(types),len(types)),-1,dtype=np.int8)
    for j,(p,v,B) in enumerate(blocks[0]):
        for k,(a,w,C) in enumerate(blocks[1]):
            for i,(b,u) in enumerate(core):
                dirs = {v,w,u}-{Z}
                T = Z if not dirs else next(iter(dirs)) if len(dirs)==1 else L
                if b and T!=u: continue
                if (T==L and (B or C)) or T in B or T in C: continue
                rk[i,j,k] = b+p+a+dim(T)
    m = np.zeros(len(types),dtype=object)
    m[-1] = 1
    for i,n in z[-1]: m[i]=n
    return core,z,rk,np.outer(m,m),[(b+2,i) for i,(b,u) in enumerate(core) if u==L]

@cache
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def transform(x,rows,axis):
    a = x.swapaxes(axis,0)
    y = a.copy()
    for j,row in enumerate(rows):
        out = y[j]
        for i,n in row:
            if n==1: out += a[i]
            elif n: out += a[i]*n
    return y.swapaxes(axis,0)

def flags(s,o,q,detail=False):
    core,z,rk,weights,tops = setup(s,o)
    marked = 6-o
    assert q+1>=marked
    zc = []
    for j,(b,u) in enumerate(core):
        row = []
        for i,(a,v) in enumerate(core[:j]):
            if a>b or not (v==Z or u==L or u==v): continue
            n = q+1-marked if u==L and v==marked else 1
            row.append((i,n*gauss(b,a,q)*q**(a*(dim(u)-dim(v)))))
        zc.append(row)
    Q = 1<<(q-1).bit_length()
    npts = (Q**6-1)//(Q-1)-(Q+1)+4*s
    # Each rank-selected flag through rank <=5 extends to a five-step
    # saturated flag; such a flag is encoded by five ordered witnesses.
    # Projected flag counts at formal q are bounded by those at Q>=q.
    bits = (npts**5).bit_length()+1
    digit = (1<<bits)-1
    chain = np.ones(rk.shape,dtype=object)
    for j in range(1,5):
        a = np.where(rk==j,chain,0)
        for ax,rows in ((2,z),(1,z),(0,zc)):
            a = transform(a,rows,ax)
        chain = np.where(rk>j,chain+(a << (bits*(1<<(j-1)))),0)
    layer = np.sum(np.where(rk==5,chain,0)*weights,axis=(1,2))
    ans = {}
    for d,i in tops:
        high = layer[i]+sum(n*layer[h] for h,n in zc[i])
        val = chain[i,-1,-1]+(high << (16*bits))
        alpha = [(val>>(bits*m)) & digit for m in range(32)]
        assert val>>(32*bits)==0 and alpha[0]==1
        beta = alpha.copy()
        for bit in (1,2,4,8,16):
            for m in range(32):
                if m&bit: beta[m] -= beta[m^bit]
        g = [0]*3
        for S in range(16):
            if not (S & (S<<1)):
                g[S.bit_count()] += beta[31^S]
        ans[d] = tuple(g)
        if detail and d==6:
            print("sharp-case alpha[0..31], bit j-1 = rank j:",alpha,flush=True)
            print("sharp-case beta[31 xor S] by stable S:",
                  [(S,beta[31^S]) for S in range(16) if not S&(S<<1)],flush=True)
    return ans

def diff(v):
    c = []
    while v:
        c.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    while c and c[-1]==0: c.pop()
    return tuple(c)

def evalnewton(c,n):
    return sum(comb(n,j)*a for j,a in enumerate(c) if j<=n)

def ratio(g):
    a,b,c = g
    return Fraction(b*b-4*a*c,b*b)

start = monotonic()
polys,small = {},{}
for s in (4,5,6):
    for o in range(4):
        rows = [flags(s,o,q) for q in range(6,23)]
        for d in range(3,7):
            cs = tuple(diff(list(col)) for col in zip(*(row[d] for row in rows)))
            assert max(map(len,cs))<=comb(d,2)+1
            polys[s,o,d] = cs
        for q in (2,4):
            if q+1>=6-o:
                row = flags(s,o,q,detail=(s,o,q)==(4,1,4))
                small.update({(s,o,d,q):g for d,g in row.items()})
    print("rank-selected flags completed for s",s,"seconds",
          round(monotonic()-start,1),flush=True)

def gamma(s,o,d,q):
    if q<6: return small[s,o,d,q]
    return tuple(evalnewton(c,q-6) for c in polys[s,o,d])

assert gamma(4,3,3,2)==(3348,68193,99519)
champkey = (4,1,6,4)
champ = ratio(gamma(*champkey))
assert champ == Fraction(727443669146141075665,1111474938734051670601)
print("below q=8: all minimizers",sorted(k for k,g in small.items() if ratio(g)==champ))
assert min(map(ratio,small.values()))==champ

def sign_tail(f,degree):
    c = diff([f(8+j) for j in range(degree+2)])
    assert len(c)<=degree+1
    if not c: return 0,8
    sign = 1 if c[-1]>0 else -1
    Q = 8
    while True:
        coeff = diff([sign*f(Q+j) for j in range(len(c))])
        if coeff[0]>0 and min(coeff)>=0: return sign,Q
        Q *= 2

Qmax = 0
for s,o,d in polys:
    def gap(q):
        a,b,c = gamma(s,o,d,q)
        return (b*b-4*a*c)*champ.denominator-champ.numerator*b*b
    sign,Q = sign_tail(gap,2*comb(d,2))
    assert sign==1
    q=8
    while q<Q:
        assert gap(q)>0
        q *= 2
    Qmax=max(Qmax,Q)
print("strict all-field rank-six lower-bound certificates for q>=8:",
      len(polys),"max nonnegative forward-difference origin",Qmax)

# Each second difference is a polynomial of degree <= binom(d,2).
for s,o,d in polys:
    if o>1: continue
    for q in range(6,6+comb(d,2)+1):
        a,b,c = [gamma(s,o+j,d,q) for j in range(3)]
        assert all(x+z==2*y for x,y,z in zip(a,b,c))
print("rank-six vector affine in overlap identically in q>=8")

decreases, tailneg, zero, thresholds = [],[],[],[]
for s,o,d in polys:
    if o==3: continue
    def change(q):
        a,b,c=gamma(s,o,d,q)
        A,B,C=gamma(s,o+1,d,q)
        return a*c*B*B-A*C*b*b
    sign,Q = sign_tail(change,4*comb(d,2))
    thresholds.append(Q)
    if sign<0: tailneg.append((s,o,d,Q))
    if sign==0: zero.append((s,o,d))
    q=8
    while q<Q:
        if change(q)<0: decreases.append((s,o,d,q))
        q*=2
    if (s,o,d,4) in small and change(4)<0: decreases.append((s,o,d,4))
print("overlap changes in D/B^2; (s,lower overlap,d,q) decreases before tails",
      sorted(decreases),"decreasing tails (q>=Q)",tailneg,
      "identically zero tails",zero,"largest sign origin",max(thresholds))
```
