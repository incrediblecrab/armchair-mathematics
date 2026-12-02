```python
from math import comb, factorial
from fractions import Fraction
from functools import cache
import numpy as np

mu = (14,13,12,11,10,9,8)
rest = (15,14,13,9,8,7,3,2,1)
areas = (6,12,18,24,36)
gaps = (1,2,4,8)
ns = (0,1,2,4,8)
pairs = sorted({(s-q,q) for s in areas for q in range(1,s//2+1)}
               | {(q+d,q) for q in range(1,13) for d in gaps} | {(2,0)})
shapes = {k:(21+k[0],20+k[1],19)+rest for k in pairs}
shapes.update({n:(23+n,22+n,21+n)+rest for n in ns})

def cells(lam, inner):
    return [(i,j) for i,a in enumerate(lam,1)
            for j in range(i+(inner[i-1] if i<=len(inner) else 0), i+a)]

def dimensions(lam):
    ranks = {}
    for i,j in cells(lam,mu):
        ranks[i,j] = 1+max(ranks.get((i-1,j),0),ranks.get((i,j-1),0))
    return len(ranks),max(ranks.values())

dims = {k:dimensions(lam) for k,lam in shapes.items()}
# Reciprocity supplies zeros at 1-h,...,0. Reserve one more value as a holdout.
stop = {k:m-h+2 for k,(m,h) in dims.items()}
T = max(stop.values())

# The upper seven rows all start in column 15. The only edge from them
# to the lower five rows is (7,15) <= (8,15).
lo = cells((8,7,3,2,1),())
ix = {c:i for i,c in enumerate(lo)}
bit_e = 1 << ix[1,8]
pred = [sum(1<<ix[c] for c in ((i-1,j),(i,j-1)) if c in ix) for i,j in lo]
ideals = [0]
for k,b in enumerate(pred):
    ideals += [a | (1<<k) for a in ideals if a&b == b]
sub = [[j for j,b in enumerate(ideals) if b&a==b] for a in ideals]
sup = [[j for j,b in enumerate(ideals) if b&a==a] for a in ideals]
F = [[int(a==0) for a in ideals]]
G = [[int(a==(1<<len(lo))-1) for a in ideals]]
for _ in range(T):
    f,g = F[-1],G[-1]
    F.append([sum(f[j] for j in js) for js in sub])
    G.append([sum(g[j] for j in js) for js in sup])
without_e = [j for j,a in enumerate(ideals) if not a&bit_e]

@cache
def weights(t):
    # S[a] counts lower fillings with e >= a: split at labels < a.
    S = [sum(F[a-1][j]*G[t-a+1][j] for j in without_e)
         for a in range(1,t+1)]
    assert S[0] == F[t][-1]
    return (S[0],)+tuple(y-x for x,y in zip(S,S[1:]))

@cache
def paths(dx,dy):
    return comb(dx+dy,dx) if min(dx,dy)>=0 else 0

def column(t,j,length,bound,pinned):
    # Source i is (-i,i+1), sink j is (length-j,bound+j).
    # If pinned, its last east step occurs at that height: remove that step.
    x,y = length-j-int(pinned),bound+j
    col = [paths(x+i,y-i-1) for i in range(1,7)]
    # For source 7 starting at height 7+a, row 7's sole entry is >= a.
    # Taking successive differences fixes that entry, weighted by S[a].
    col.append(sum(w*paths(x+7,y-7-a) for a,w in enumerate(weights(t),1)))
    return col

def eliminate(M,r):
    prev = 1
    for i in range(r):
        pivot = M[i][i]
        assert pivot>0
        for j in range(i+1,len(M)):
            row,top,c = M[j],M[i],M[j][i]
            row[i+1:] = [(pivot*a-c*b)//prev for a,b in zip(row[i+1:],top[i+1:])]
        prev = pivot
    return prev

def projected(t,k):
    lens = ([7,7,7] if k==2 else [9,9,9])+[4,4,4,1]
    cols = [column(t,j+1,lens[j],t,False) for j in range(k,7)]
    cols += [column(t,j+1,lens[j],a,True) for j in range(k) for a in range(1,t+1)]
    M = [list(row) for row in zip(*cols)]
    M = M[k:]+M[:k]
    r = 7-k
    D = eliminate(M,r)
    # Each projected column is scaled by D. The k-column determinant
    # divided by D^(k-1) is the integrated, exactly pinned base count.
    return D,[list(zip(*(row[r+j*t:r+(j+1)*t] for row in M[r:]))) for j in range(k)]

def direct(t,lam):
    cols = [column(t,j,lam[j-1]-mu[j-1],t,False) for j in range(1,8)]
    M = [list(row) for row in zip(*cols)]
    eliminate(M,6)
    return M[-1][-1]

def ideal_count(lam):
    @cache
    def rec(i,cap):
        if i==len(lam): return 1
        low = mu[i] if i<len(mu) else 0
        return sum(rec(i+1,max(0,a-1)) for a in range(low,min(cap,lam[i])+1))
    return rec(0,lam[0])

values = {k:[] for k in shapes}
for t in range(1,max(stop[k] for k in pairs)+1):
    D,(A,B) = projected(t,2)
    pins = []
    for v,(b0,b1) in enumerate(B):
        nums = [a0*b1-a1*b0 for a0,a1 in A[:v+1]]
        assert all(z>=0 and z%D==0 for z in nums)
        pins.append([z//D for z in nums])
    @cache
    def vec(s,k):
        return [comb(i+s,k) if 0<=k<=i+s else 0 for i in reversed(range(t))]
    for p,q in pairs:
        key = (p,q)
        if t>stop[key]: continue
        a,b,c,d = vec(p,p),vec(q,q),vec(q,q-1),vec(p,p+1)
        total = sum(z*(a[u]*b[v]-c[u]*d[v])
                    for v,row in enumerate(pins) for u,z in enumerate(row))
        values[key].append(total)
        if t in (1,2,stop[key]): assert total==direct(t,shapes[key])
    vec.cache_clear()

def coefficients(key):
    m,h = dims[key]
    start = 1-h
    y = [0]*h+values[key][:-1]
    assert len(y)==m+1
    scale = factorial(m)
    P = [0]*(m+1)
    basis = [1]
    for k in range(m+1):
        a = y[0]*(scale//factorial(k))
        for j,b in enumerate(basis): P[j] += a*b
        s = start+k
        basis = [b-s*c for b,c in zip([0]+basis,basis+[0])]
        y = [b-a for a,b in zip(y,y[1:])]
    def evaluate(x):
        v = 0
        for c in reversed(P): v = v*x+c
        assert v%scale==0
        return v//scale
    assert P[0]==0 and P[-1]>0 and evaluate(stop[key])==values[key][-1]
    assert values[key][0]==1 and values[key][1]==ideal_count(shapes[key])
    neg = [j for j,c in enumerate(P) if c<0]
    if neg:
        y = [evaluate(x) for x in range(m+1)]
        chains = []
        while y:
            chains.append(y[0])
            y = [b-a for a,b in zip(y,y[1:])]
        print("NEGATIVE",key,shapes[key],mu,neg[0],Fraction(P[neg[0]],scale),
              "strict-chain certificate",chains,flush=True)
    return Fraction(P[1],scale),sum(c>0 for c in P),len(neg)

results = {k:coefficients(k) for k in pairs}
assert results[2,0][0]==Fraction(1,14486550)
print("two-row shapes incl. control, positive coefficients, negative coefficients:",
      len(pairs),sum(v[1] for v in results.values()),sum(v[2] for v in results.values()))
print("control (linear, degree, count at 2):",results[2,0][0],dims[2,0][0],values[2,0][1])
for s in areas:
    ks = [(s-q,q) for q in range(1,s//2+1)]
    ell = [results[k][0] for k in ks]
    print("area",s,"min",ks[ell.index(min(ell))],min(ell),"max",ks[ell.index(max(ell))],max(ell),
          "signs of changes toward balance",''.join('+' if b>a else '-' if b<a else '=' for a,b in zip(ell,ell[1:])))
for d in gaps:
    seq = [results[q+d,q][0] for q in range(1,13)]
    print("gap",d,"q=1,12:",seq[0],seq[-1],"strict decreases",sum(b<a for a,b in zip(seq,seq[1:])))
print("two-row minimum:", min((results[k][0],k) for k in pairs),flush=True)

for t in range(1,max(stop[n] for n in ns)+1):
    D,(A,B,C) = projected(t,3)
    den = D*D
    arr = np.zeros((t,t,t),dtype=object)
    for v,(d,e,f) in enumerate(B):
        for u,(a,b,c) in enumerate(A[:v+1]):
            x,y,z = b*f-c*e,c*d-a*f,a*e-b*d
            nums = [x*g+y*h+z*i for g,h,i in C[v:]]
            assert all(vv>=0 and vv%den==0 for vv in nums)
            arr[u,v,v:] = [vv//den for vv in nums]
    idx = np.arange(t)
    invalid = ((idx[:,None,None]>idx[None,:,None]) | (idx[None,:,None]>idx[None,None,:]))
    active = [n for n in ns if t<=stop[n]]
    for n in range(max(active)+1):
        if n in active:
            total = int(arr.sum())
            values[n].append(total)
            if t in (1,2,stop[n]): assert total==direct(t,shapes[n])
        if n<max(active):
            for axis in (0,1,2):
                np.cumsum(arr,axis=axis,out=arr)
            arr[invalid] = 0

for n in ns:
    results[n] = coefficients(n)
    ell,pos,neg = results[n]
    print("three-row n,degree,linear,positive,negative,count at 2:",
          n,dims[n][0],ell,pos,neg,values[n][1])
print("all: shapes, positive-degree coefficients, positive, negative:",
      len(shapes),sum(m for m,h in dims.values()),
      sum(v[1] for v in results.values()),sum(v[2] for v in results.values()))
```
