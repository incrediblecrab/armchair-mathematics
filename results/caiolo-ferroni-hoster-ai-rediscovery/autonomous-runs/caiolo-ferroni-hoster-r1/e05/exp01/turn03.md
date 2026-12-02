```python
from itertools import product, combinations_with_replacement
from functools import cache
from fractions import Fraction
from math import comb, prod
from time import monotonic
import numpy as np
import sympy as sp

# Attempt to exclude ALL three-block sizes and capacities in the rank range,
# not just sampled sizes or k near a threshold.
start = monotonic()
bits = 192
B = 1 << bits
A = [(-1)**d * sum(B**i for i in range(d+1)) for d in range(18)]
rhs = [(-B)**d for d in range(18)]
F = [1]
for d in range(1,18):
    F.append(-sum(comb(d,j)*F[j]*A[d-j] for j in range(d)))
FA = [[F[j]*A[d-j] for j in range(d+1)] for d in range(18)]

def canonical(v):
    return tuple(sorted((1 if a==1 else n,a) for n,a in v if a))

@cache
def upper(blocks):
    if not blocks:
        return 1
    r = sum(a for n,a in blocks)
    choices = [[(j,comb(n,j),(n-j,a-j)) for j in range(min(n+1,a))]
               + [(a,1,(0,0))] for n,a in blocks]
    z = rhs[r]
    for v in product(*choices):
        d = sum(j for j,w,b in v)
        if d:
            z -= A[d]*prod(w for j,w,b in v)*upper(canonical(b for j,w,b in v))
    return z

@cache
def outside_weights(caps):
    # W_u = sum over nonfull occupancies s, |s|=u, of
    # prod binom(n_i,s_i) H*_{product of residual uniform lattices}.
    # In a chain, the LAST proper subset chosen in block i has size <=a_i-1;
    # all earlier choices lie in it. Thus W has binomial degree <=a_i-1
    # separately. Evaluate its polynomial continuation at 0,...,a_i-1
    # (zero binomial transitions omitted) and take forward differences.
    idx = list(product(*(range(a) for a in caps)))
    U = sum(a-1 for a in caps)
    vals = {}
    for n in idx:
        w = [0]*(U+1)
        for s in product(*(range(v+1) for v in n)):
            child = canonical((v-j,a-j) for v,a,j in zip(n,caps,s))
            w[sum(s)] += prod(comb(v,j) for v,j in zip(n,s))*upper(child)
        vals[n] = w
    out = {}
    for p in idx:
        w = [0]*(U+1)
        for n in product(*(range(i+1) for i in p)):
            c = (-1)**(sum(p)-sum(n))*prod(comb(i,j) for i,j in zip(p,n))
            for u,z in enumerate(vals[n]):
                w[u] += c*z
        out[p] = w
    return out

@cache
def bridge(b,u,j):
    return -sum(comb(u,h)*FA[b+u][j+h] for h in range(u+1))

@cache
def axis_data(a,k):
    # State (l,h) is either the size n=a+l, 1<=l<k, h=0,
    # or the h-th forward difference in n at n=a+k.
    states = [(l,0) for l in range(1,k)]+[(k,h) for h in range(a+k)]
    M = np.array([[comb(a+l,p-h) if 0<=p-h<=a+l else 0
                   for p in range(a+k)] for l,h in states],dtype=object)
    return states,M

def tensor(a,k):
    r = sum(a)+k
    axes = [axis_data(c,k) for c in a]
    dims = tuple(len(s) for s,M in axes)
    Y = np.zeros(dims,dtype=object)
    sl,order = [],[]
    for i,(ss,M) in enumerate(axes):
        shape = [1]*3
        shape[i] = -1
        sl.append(np.array([l for l,h in ss]).reshape(shape))
        order.append(np.array([h for l,h in ss]).reshape(shape))
    for mask in range(1,8):
        I = [i for i in range(3) if mask>>i&1]
        O = [i for i in range(3) if not(mask>>i&1)]
        b = k+sum(a[i] for i in I)
        lens = tuple(a[i]+(k if i in I else 0) for i in range(3))
        T = np.zeros(lens,dtype=object)
        # Inside a full block of the first high flat, choose p_i elements
        # of its low subflat, gaining a binom(n_i,p_i) factor.
        low = [(p,sum(p)) for p in product(*(range(lens[i]) for i in I))
               if sum(max(0,v-a[i]) for i,v in zip(I,p)) < k]
        for po,w in outside_weights(tuple(a[i] for i in O)).items():
            if mask == 7:
                C = [F[j]*(rhs[r-j]-A[r-j]) for j in range(b)]
            else:
                C = [sum(z*bridge(b,u,j) for u,z in enumerate(w))
                     for j in range(b)]
            idx = [0]*3
            for i,v in zip(O,po):
                idx[i] = v
            for p,j in low:
                for i,v in zip(I,p):
                    idx[i] = v
                T[tuple(idx)] = C[j]
        # Transform binom(n_i,p_i) into its value or its forward difference:
        # Delta^h binom(n_i,p_i) = binom(n_i,p_i-h).
        for i in sorted(range(3),key=lambda i:Fraction(dims[i],lens[i])):
            T = np.moveaxis(np.tensordot(axes[i][1][:,:lens[i]],T,
                                         axes=(1,i)),0,i)
        # Eligibility is constant on each cell, even on an unbounded ray.
        Y += np.where(sum(sl[i] for i in I)>=k,T,0)
    return Y,sum(sl)>k,sum(order)==0

def unpack(z,r):
    h = []
    for _ in range(r):
        c = z & (B-1)
        if c>=B//2:
            c -= B
        h.append(c)
        z = (z-c)>>bits
    assert z==0 and h==h[::-1]
    return h

def direct(n,a,k):
    flats = {}
    for s in product(*(range(b+1) for b in n)):
        e = sum(max(0,i-j) for i,j in zip(s,a))
        if e<k or all(i<j or i==b for i,j,b in zip(s,a,n)):
            flats[s] = sum(s)-max(0,e-k)
    P = {}
    for s in sorted(flats,key=flats.get,reverse=True):
        P[s] = rhs[flats[n]-flats[s]]-sum(
            A[flats[t]-flats[s]]*z*prod(comb(b-i,j-i) for b,i,j in zip(n,s,t))
            for t,z in P.items() if all(i<=j for i,j in zip(s,t)))
    return P[(0,0,0)]

def reconstruct(Y,a,k,n):
    choices = []
    for b,c in zip(n,a):
        if b-c<k:
            choices.append([(b-c-1,1)])
        else:
            choices.append([(k-1+j,comb(b-c-k,j))
                            for j in range(min(c+k-1,b-c-k)+1)])
    return sum(prod(w for i,w in v)*Y[tuple(i for i,w in v)]
               for v in product(*choices))

a0,k0 = (1,2,3),3
Y,_,_ = tensor(a0,k0)
for n in ((3,5,7),(5,7,9)):
    assert reconstruct(Y,a0,k0,n)==direct(n,a0,k0)
print("Mixed-cell and all-tail direct occupancy checks passed.",flush=True)

mags = {
 9:"1/64 3/16 3/2",10:"5/512 3/32 1/2",11:"5/1024 7/128 5/16 2",
 12:"5/2048 5/128 3/16 7/8",13:"3/2048 3/128 1/8 7/16 3",
 14:"7/8192 1/64 5/64 5/16 5/4",15:"1/2048 3/256 7/128 3/16 5/8 7/2",
 16:"1/4096 7/1024 5/128 1/8 7/16 3/2",
 17:"5/32768 5/1024 7/256 3/32 1/4 7/8 5"}
def gamma(h,r):
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(comb(r-1-2*j,i-j)*z for j,z in enumerate(g)))
    return g

def test_forms(r):
    qs = [Fraction(s) for s in mags[r].split()]
    d = (r-1)//2
    W = []
    for j in range(d+1):
        g = gamma([int(i==j) for i in range(d+1)],r)
        W.append([g[0]]+[(-1)**i*sum(c*(-q.numerator)**h*q.denominator**(d-h)
                                     for h,c in enumerate(g))
                         for i,q in enumerate(qs,1)]+[g[-1]])
    return tuple(zip(*W))

def sturm(h):
    x = sp.Symbol("x")
    p = sp.Poly.from_list(h[::-1],x,domain=sp.QQ)
    result = []
    for f,m in p.sqf_list()[1]:
        C = f.sturm()
        def var(v):
            s = [sp.sign(z) for z in v if z]
            return sum(i!=j for i,j in zip(s,s[1:]))
        result.append((f.as_expr(),m,(var([q.LC()*(-1)**q.degree() for q in C]),
                                      var([q.eval(0) for q in C]),
                                      var([q.LC() for q in C]))))
    return result

for r in range(9,18):
    W = test_forms(r)
    passed = profiles = cells = nonzero = base_misses = 0
    margins = [None]*len(W)
    first = None
    for a in combinations_with_replacement(range(1,r-2),3):
        k = r-sum(a)
        if k<1:
            continue
        profiles += 1
        # Bound signed digits for mixed differences of actual sampled H's.
        N = sum(2*c+2*k-1 for c in a)
        max_order = sum(c+k-1 for c in a)
        assert 2**(max_order+r-1)*N**r < B//2
        Y,valid,base = tensor(a,k)
        bases = set(Y[valid&base])
        assert 0 not in bases
        cells += int(np.count_nonzero(valid&base))
        vals = set(Y[valid])
        vals.discard(0)
        nonzero += len(vals)
        ok = True
        for z in vals:
            h = unpack(z,r)
            v = [sum(i*j for i,j in zip(row,h)) for row in W]
            isbase = z in bases
            if isbase:
                margins = [w if m is None else min(w,m) for w,m in zip(v,margins)]
            if min(v)<0 or (isbase and min(v)==0):
                ok = False
                if first is None:
                    first = (a,k,isbase,[i for i,t in enumerate(v) if t<=0],
                             gamma(h,r))
                if isbase:
                    base_misses += 1
                    cert = sturm(h)
                    if sum(m*(V[0]-V[1]) for f,m,V in cert) != r-1:
                        idx = np.argwhere(valid & base & (Y==z))[0]
                        n = tuple(c+axis_data(c,k)[0][int(i)][0] for c,i in zip(a,idx))
                        print("CANDIDATE n,a,k",n,a,k,"H ascending",h,
                              "sqf/Sturm",cert,flush=True)
                        raise SystemExit
        passed += ok
    print("rank",r,"capacity/k profiles certified",passed,"/",profiles,
          "valid size cells",cells,"distinct nonzero coefficients summed per profile",nonzero,
          "base grid misses",base_misses,"min base margins",margins,
          "first certificate miss",first,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>245:
        break
```
