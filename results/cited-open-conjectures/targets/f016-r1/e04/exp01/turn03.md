```python
from itertools import product, combinations, permutations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

# Certified identity counts from turn 2, at m=0,...,8.
data = """
1 1 9 45 168 522 1422 3501 7947 16866
3 1 18 162 957 4212 14940 44991 119241 285354
4 1 27 279 1815 8667 32886 104586 289638 718245
5 1 36 522 4428 25308 108378 375003 1104147 2867526
7 1 45 801 7329 42624 182142 625167 1823535 4692888
8 1 27 369 3162 18027 76374 260844 758250 1946259
9 1 36 630 5757 33705 145269 502776 1477530 3827349
11 1 45 837 7815 45999 198207 684558 2006514 5184045
12 1 54 1071 10068 58959 252297 865707 2523105 6487146
13 1 63 1314 12636 74772 321624 1106613 3230073 8311752
15 1 72 1476 13854 80694 343548 1173771 3408867 8738838
24 1 54 1071 10002 57906 244881 831282 2400120 6120999
25 1 63 1386 13974 85356 375066 1309896 3865248 10028223
27 1 72 1701 17706 109719 485541 1702035 5032593 13071582
28 1 81 1881 18672 111825 483525 1667670 4872996 12544569
29 1 90 2178 21942 132255 573669 1981881 5796477 14929614
31 1 99 2340 23241 138906 599238 2062404 6015366 15460947
56 1 81 1530 13368 73998 303687 1009536 2870568 7236531
57 1 90 1926 18366 107820 461088 1579680 4595868 11795967
59 1 99 2322 23043 137772 594648 2047554 5974380 15360561
60 1 108 2394 22740 132345 561447 1910724 5528772 14126985
61 1 117 2718 26334 154719 659691 2251665 6527097 16697358
63 1 126 2907 27876 162585 689715 2345553 6780735 17309772
"""
identity = {r[0]:r[1:] for line in data.splitlines() if (r:=list(map(int,line.split())))}

X = list(product(range(3), repeat=2))
G = {(a,b,c):tuple(3*((x+a)%3)+(y+b*x+c)%3 for x,y in X)
     for a,b,c in product(range(3),repeat=3)}
subs = set(combinations(range(9),4))
O = []
while subs:
    v = min(subs)
    o = {tuple(sorted(g[i] for i in v)) for g in G.values()}
    O.append(o)
    subs -= o
weights = dict(zip(identity,[2,1,1,2,1,3,6,3,3,6,3,3,6,3,3,6,3,1,2,1,1,2,1]))
assert sum(weights.values()) == 63

def cycles(g):
    todo = set(range(9))
    out = []
    while todo:
        i = min(todo)
        D = []
        while i in todo:
            todo.remove(i)
            D.append(i)
            i = g[i]
        out.append(tuple(D))
    return sorted(out, key=lambda D:(len(D),D))

def projection(S,ds):
    # Coordinates are SUMS along cycles. Dividing by the cycle lengths
    # gives the orbit average; the last cycle sum is determined by the rest.
    return tuple(sorted({tuple(sum(i in s for i in D) for D in ds[:-1]) for s in S}))

@lru_cache(None)
def possible_normals(allpts):
    V = np.array(allpts,dtype=np.int64)
    n,d = V.shape
    blocks = V[np.array(list(combinations(range(n),d)))]
    delta = blocks[:,1:,:]-blocks[:,:1,:]
    rows = np.arange(d-1)
    cof = []
    for omit in range(d):
        cols = [i for i in range(d) if i!=omit]
        det = np.zeros(len(blocks),dtype=np.int64)
        for p in permutations(range(d-1)):
            inv = sum(i>j for i,j in combinations(p,2))
            det += (-1)**(inv+omit)*delta[:,rows,[cols[i] for i in p]].prod(axis=1)
        cof.append(det)
    A = np.column_stack(cof)
    A = A[np.any(A,axis=1)]
    A //= np.gcd.reduce(abs(A),axis=1)[:,None]
    return np.unique(np.concatenate([A,-A]),axis=0)

@lru_cache(None)
def fixed_hull(allpts,pts):
    # Every facet contains d affinely independent projected points. All its
    # primitive normals occur above. Keep the inclusion-maximal exposed faces.
    V = np.array(pts,dtype=np.int64)
    n,d = V.shape
    A = possible_normals(allpts)
    h = A @ V.T
    b = h.max(axis=1)
    tight = h == b[:,None]
    masks = tight @ (np.int64(1) << np.arange(n,dtype=np.int64))
    faces = {int(m):i for i,m in enumerate(masks) if int(m).bit_count() >= d}
    assert (1<<n)-1 not in faces
    kept = []
    for m in sorted(faces,key=int.bit_count,reverse=True):
        if not any((m&k)==m for k in kept):
            kept.append(m)
    idx = [faces[m] for m in kept]
    return A[idx],b[idx]

@lru_cache(None)
def ambient(m,lens):
    d = len(lens)-1
    y = np.indices((m+1,)*d,dtype=np.int64).reshape(d,-1).T
    s = y * np.array(lens[:-1])
    last = 4*m-s.sum(axis=1)
    return s[(last>=0)&(last<=lens[-1]*m)&(last%lens[-1]==0)]

@lru_cache(None)
def fixed_samples(allpts,pts,lens):
    A,b = fixed_hull(allpts,pts)
    d = len(lens)-1
    return [int(np.all(ambient(m,lens) @ A.T <= m*b,axis=1).sum())
            for m in range(3*(d+2))]

def interpolate(values,period,d,K):
    out = [None]*(K+1)
    for r in range(period):
        v = values[r::period][:d+1]
        assert len(v)==d+1
        dif = []
        while v:
            dif.append(v[0])
            v = [b-a for a,b in zip(v,v[1:])]
        for k in range(r,K+1,period):
            out[k] = sum(a*comb((k-r)//period,j) for j,a in enumerate(dif))
    assert out[:len(values)] == values
    return out

def traces(F,lens):
    T = F.copy()
    for ell in lens:
        s = 3*ell
        for k in range(len(T)-1,s-1,-1):
            T[k] -= T[k-s]
    return T

keys = [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,1,0),(1,2,0)]
Ds = [cycles(G[key]) for key in keys]
Ls = [tuple(map(len,ds)) for ds in Ds]
allsub = set.union(*O)
full = [projection(allsub,ds) for ds in Ds[1:]]
chars = list(product(range(3),repeat=2))
K = 35
weighted = Counter()
by_degree = {k:[] for k in range(4,27)}
zeros = Counter()
negative = []
witnesses = []
for mask,F0 in identity.items():
    S = set.union(*(o for i,o in enumerate(O) if mask>>i&1))
    Fs = [interpolate(F0,1,8,K)]
    for allpts,ds,lens in zip(full,Ds[1:],Ls[1:]):
        pts = projection(S,ds)
        samples = fixed_samples(allpts,pts,lens)
        assert samples[0]==1
        assert samples[1]==sum(all(len(set(D)&set(s)) in (0,len(D)) for D in ds) for s in S)
        Fs.append(interpolate(samples,3,len(ds)-1,K))
    Ts = [traces(F,lens) for F,lens in zip(Fs,Ls)]
    assert all(not any(T[27:]) for T in Ts)
    deg = max(k for k,a in enumerate(Ts[0]) if a)
    for k in range(4,27):
        t = [T[k] for T in Ts]
        nums = [t[0]+2*t[1]+sum((6 if (u*a+v*b)%3==0 else -3)*s
                                 for (a,b,_),s in zip(keys[2:],t[2:]))
                for u,v in chars]
        assert all(n%27==0 for n in nums)
        mult = [n//27 for n in nums]
        assert (t[0]-t[1])%9==0
        nonlinear = (t[0]-t[1])//9
        assert sum(mult)+6*nonlinear == t[0]
        for ch,n in zip(chars,mult):
            weighted[(n>0)-(n<0)] += weights[mask]
            if n<0 or nonlinear<0:
                negative.append((mask,k,ch,n,nonlinear,t))
            if n==0 and t[0]!=0:
                zeros[k] += weights[mask]
        if t[0]:
            by_degree[k].append((min(mult),mask,chars[mult.index(min(mult))],deg))
            if mask!=1 and k<=deg-3:
                witnesses.append((min(mult),mask,k,chars[mult.index(min(mult))],t))
        if mask in (1,3,8,63) and k in (4,6):
            print("sample mask,k,F(k),T(k),multiplicities in lex character order:",
                  mask,k,[F[k] for F in Fs],t,mult)
print("Actual 63 masks, 9 characters, degrees 4..26, multiplicity sign counts:",dict(weighted))
print("Zeros of linear characters in nonzero coefficients (weighted, by degree):",dict(zeros))
print("Per-degree minima on nonzero coefficients: k -> (minimum, mask, (u,v), last degree)")
for k,vs in by_degree.items():
    print(k,min(vs) if vs else None)
print("Smallest five nonsimplex minima excluding the top three degrees:",sorted(witnesses)[:5])
print("Negative entries:",len(negative),negative[:20])
```
