```python
from itertools import combinations, combinations_with_replacement
from functools import reduce, lru_cache
from operator import xor, and_
from collections import Counter
from math import comb, factorial
import numpy as np

U = (1, 2, 4, 8, 16, 31)
def table(cols):
    a = [0]
    for c in cols:
        a += [x ^ c for x in a]
    return a

# Check the proposed perfect-matching nef witnesses on actual primal flats.
def matchings(S):
    if not S:
        yield ()
        return
    i, *rest = S
    for j in rest:
        for m in matchings([k for k in rest if k != j]):
            yield ((i,j),) + m

unit = (1,2,4,8,16,0)  # first five coordinates; sixth determined by parity
masks = [sum(1 << (unit[i]^unit[j]) for i,j in m)
         for m in matchings(list(range(6)))]
top = (1 << 32) - 2
def kernel(h):
    return sum(1 << x for x in range(1,32) if (x & h).bit_count()%2 == 0)
hyp = [kernel(h) for h in range(1,32)]
flats = {top}
for H in hyp:
    flats |= {F & H for F in flats}
z = dict.fromkeys(flats,0)
z[top] = 3
for h in U:
    z[kernel(h)] = 2
for h,j in combinations(U,2):
    z[kernel(h^j)] = z[kernel(h) & kernel(j)] = 1
tight = {}
for F in flats:
    counts = [(F & m).bit_count() for m in masks]
    assert min(counts) >= z[F]
    tight[F] = sum(1 << i for i,v in enumerate(counts) if v == z[F])
interval_hist = Counter((tight[F] & tight[G]).bit_count()
                        for F in flats for G in flats if F != G and F & G == F)
rank = {F:(F.bit_count()+1).bit_length()-1 for F in flats}
covers = {F:[G for G in flats if rank[G] == rank[F]+1 and F & G == F]
          for F in flats}
flag_hist = Counter()
def walk(F, allowed):
    if F == top:
        flag_hist[allowed.bit_count()] += 1
        return
    for G in covers[F]:
        walk(G, allowed & tight[G])
walk(0,tight[0])
print("flats, matching witnesses per strict interval and per complete flag:",
      len(flats),sorted(interval_hist.items()),sorted(flag_hist.items()),flush=True)

# Independent LLPP computation. h_F = alpha - sum_{G >= F, G proper} x_G.
# In this basis each frame has coefficients +1 on its 15 rank-three
# flats, -3 on its six frame hyperplanes, and +6 on E (h_E = alpha).
def simplicial(f):
    y = {0:6}
    for h in f:
        y[1 << h] = -3
    for h,j in combinations(f,2):
        y[(1 << h) | (1 << j) | (1 << (h^j))] = 1
    return y  # keys are the nonzero vectors of F^perp as a bit mask
Y = simplicial(U)
for F in flats:
    annih = sum(1 << h for h in range(1,32) if F & kernel(h) == F)
    assert sum(v for A,v in Y.items() if annih & A == annih) == z[F]

frames = set()
for b in combinations(range(1,32),5):
    c = reduce(xor,b)
    if c > b[-1] and len(set(table(b))) == 32:
        frames.add(b+(c,))
gens = []
for j in range(5):
    p = list(U)
    p[j],p[j+1] = p[j+1],p[j]
    gens.append(table(p[:5]))
reps = []
while frames:
    f = min(frames)
    frames.remove(f)
    stack = [f]
    size = 0
    while stack:
        w = stack.pop()
        size += 1
        for t in gens:
            v = tuple(sorted(t[x] for x in w))
            if v in frames:
                stack.append(v)
                frames.remove(v)
    reps.append((f,size))

@lru_cache(None)
def multisets(s,d):
    return np.array(list(combinations_with_replacement(range(s),d)),dtype=np.int16)

def llpp(f,params):
    Z = simplicial(f)
    keys = sorted(Y.keys() | Z.keys())
    ann = np.array(keys,dtype=np.uint32)
    rank3 = np.array([s.bit_count()==3 for s in keys])
    ys = [np.array([n*Y.get(s,0)+k*Z.get(s,0) for s in keys],dtype=np.int64)
          for n,k in params]
    Q, V = [1]*len(ys),[0]*len(ys)
    for d in range(1,5):
        T = multisets(len(keys),d)
        ok = np.ones(len(T),dtype=bool)
        # LLPP dragon Hall-Rado: for every submultiset of length j its
        # join must have rank > j. Ranks here are all at least three.
        for i in range(d-2):
            ok &= ~((T[:,i] == T[:,i+2]) & rank3[T[:,i]])
        if d == 4:
            ok &= reduce(and_,(ann[T[:,i]] for i in range(4))) == 0
        T = T[ok].T
        earlier,den = [],np.ones(len(T[0]),dtype=np.int64)
        for i in range(d):
            count = sum((T[j]==T[i]).astype(np.int16) for j in range(i))
            earlier.append(count)
            den *= count+1
        mult = factorial(d)//den
        for p,y in enumerate(ys):
            w = mult.copy()
            for i in range(d):
                w *= y[T[i]]-earlier[i]
            s = int(w.sum())
            assert s % factorial(d) == 0
            Q[p] += (-1)**d*(s//factorial(d))
            if d == 4:
                w = mult.copy()
                for t in T:
                    w *= y[t]
                V[p] = int(w.sum())
    return list(zip(V,Q))

def geometric(f,n,k):
    a = 3*(n+k)
    b = Counter()
    c = Counter()
    for frame,coeff in [(U,n),(f,k)]:
        for i in frame:
            b[i] += 2*coeff
        for i,j in combinations(frame,2):
            b[i^j] += coeff
            c[tuple(sorted((i,j,i^j)))] += coeff
    V = a**4-sum(t**4 for t in b.values())
    Q = comb(a-1,4)-sum(comb(t,4) for t in b.values())
    for l,t in c.items():
        s = sum(b[h] for h in l)-a
        V += 4*s*t**3-6*t**4
        Q += (s+1)*comb(t,3)-6*comb(t+1,4)
    return V,Q

params = [(n,k) for k in (1,2) for n in range(1,5)]
vol = Counter()
mins = {1:Counter(),2:Counter()}
low = {1:[None]*4,2:[None]*4}
agreement = 0
for f,size in reps:
    extra = [(i,0) for i in range(1,5)] if f == U else []
    vals = llpp(f,params+extra)
    assert vals == [geometric(f,n,k) for n,k in params+extra]
    agreement += len(vals)
    if extra:
        print("independent LLPP single-frame controls:",vals[-4:],flush=True)
    vol[vals[0][0]] += 1
    if vals[0][0] == 0:
        assert f == U
        continue
    for k in (1,2):
        q = [v[1] for v in vals[4*(k-1):4*k]]
        mins[k][q[0]] += 1
        for j in range(4):
            a = q[0]
            low[k][j] = a if low[k][j] is None else min(a,low[k][j])
            q = [v-u for u,v in zip(q,q[1:])]
print("double cosets, labelled frames, exact (V,Q) LLPP/blowup agreements:",
      len(reps),sum(s for f,s in reps),agreement)
print("V(1,1) range among positive orbits:",min(v for v in vol if v),max(vol))
print("componentwise minima of (Q(1),Delta Q(1),Delta^2 Q(1),Delta^3 Q(1)):",low)
print("smallest Q(1) and number attaining, by k:",
      [(k,min(h),h[min(h)]) for k,h in mins.items()])
```
