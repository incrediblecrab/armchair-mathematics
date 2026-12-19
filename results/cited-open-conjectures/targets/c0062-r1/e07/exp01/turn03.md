```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, prod
import numpy as np

@cache
def parts(n, cap=10):
    if not n:
        return ((),)
    return tuple((i,) + p for i in range(1, min(n, cap)+1) for p in parts(n-i, i))

@cache
def conj(p):
    return tuple(sum(w >= j for w in p) for j in range(1, max(p, default=0)+1))

@cache
def cells(p):
    return {(r,j): (w-j-1, conj(p)[j]-r-1)
            for r,w in enumerate(p) for j in range(w)}

@cache
def c(p):
    return Counter((a,l+1) for a,l in cells(p).values())

def vertical(p,v):
    return len(p) >= len(v) and all(
        x-(v[i] if i < len(v) else 0) in (0,1) for i,x in enumerate(p))

def psi(p,v):
    cp,cv = cells(p),cells(v)
    new = cp.keys()-cv.keys()
    rows,cols = {r for r,j in new},{j for r,j in new}
    f = Counter()
    for r,j in cv:
        if j in cols and r not in rows:
            a,l = cp[r,j]
            b,m = cv[r,j]
            f[a,l+1] += 1
            f[b+1,m] += 1
            f[a+1,l] -= 1
            f[b,m+1] -= 1
    return f

@cache
def gauss(n,r):
    if r in (0,n):
        return (1,)
    assert 0 < r < n
    z = [0]*(r*(n-r)+1)
    for i,x in enumerate(gauss(n-1,r-1)):
        z[i] += x
    for i,x in enumerate(gauss(n-1,r)):
        z[i+r] += x
    return tuple(z)

@cache
def hl(p,v):
    cp,cv = conj(p)+(0,),conj(v)
    w = np.array([1], dtype=object)
    for j in range(len(cp)-1):
        m = cp[j]-cp[j+1]
        r = cp[j]-(cv[j] if j < len(cv) else 0)
        if r not in (0,m):
            w = np.convolve(w, np.array(gauss(m,r), dtype=object))
    return w

one = np.ones((1,1), dtype=object)

def times(A,fs):
    for (a,b),e in fs.items():
        assert e >= 0 and a+b > 0
        for _ in range(e):
            x,y = A.shape
            z = np.zeros((x+a,y+b), dtype=object)
            z[:x,:y] = A
            z[a:,b:] -= A
            A = z
    return A

def plus(A,B,sign):
    if A is None:
        return B.copy() if sign == 1 else -B
    x,y = A.shape
    u,v = B.shape
    if u > x or v > y:
        z = np.zeros((max(x,u),max(y,v)), dtype=object)
        z[:x,:y] = A
        A = z
    if sign == 1:
        A[:u,:v] += B
    else:
        A[:u,:v] -= B
    return A

def divide(A,fs):
    for (a,b),e in fs.items():
        for _ in range(e):
            x,y = A.shape
            assert x > a and y > b
            u,v = a,b
            while u < x and v < y:
                A[u:,v:] += A[:x-u,:y-v]
                u,v = 2*u,2*v
            assert (not a or not A[x-a:,:].any()) and (not b or not A[:,y-b:].any())
            A = A[:x-a,:y-b].copy()
    i,j = np.nonzero(A)
    return A[:max(i)+1,:max(j)+1].copy()

def build():
    P = {(): {():one}}
    data = {}
    for n in range(1,11):
        for lam in parts(n):
            nu = tuple(x-1 for x in lam if x > 1)
            assert not any(psi(lam,nu).values())
            f = c(lam).copy()
            f.subtract(c(nu))
            assert not (-f)
            terms,den = [],Counter()
            for beta in parts(n):
                if beta == lam or not vertical(beta,nu):
                    continue
                assert beta < lam and beta in P
                g = c(lam).copy()
                g.subtract(c(beta))
                g.update(psi(beta,nu))
                terms.append((beta,g))
                den |= -g
            main = {}
            for v,A in P[nu].items():
                for mu in parts(n):
                    if vertical(mu,v):
                        w = hl(mu,v)
                        V = A if len(w)==1 else np.array(
                            [np.convolve(row,w) for row in A], dtype=object)
                        main[mu] = plus(main.get(mu),V,1)
            result = {mu:times(A,f+den) for mu,A in main.items()}
            for beta,g in terms:
                u = g.copy()
                u.update(den)
                assert not (-u)
                for mu,A in P[beta].items():
                    result[mu] = plus(result.get(mu),times(A,+u),-1)
            P[lam] = {}
            for mu,A in result.items():
                if A.any():
                    B = divide(A,den)
                    P[lam][mu] = B
                    if mu != lam:
                        data[lam,mu] = [(int(i),int(j),int(B[i,j]))
                                        for i,j in zip(*np.nonzero(B))]
            assert np.array_equal(P[lam][lam],times(one,c(lam)))
            q,t,u = 3,2,2**(n+1)
            lhs = 0
            for mu,A in P[lam].items():
                val = sum(q**i * sum(x*t**j for j,x in enumerate(row))
                          for i,row in enumerate(A))
                lhs += val * Fraction(t**sum(i*x for i,x in enumerate(mu)) *
                    prod(1-Fraction(u,t**j) for j in range(len(mu))),
                    prod(1-t**j for m in Counter(mu).values() for j in range(1,m+1)))
            assert lhs == prod(t**r-q**j*u for r,j in cells(lam))
    return data

def quotient(B,n,k):
    p = [0]*(1+max(k*i+j for i,j,z in B))
    for i,j,z in B:
        p[k*i+j] += z
    for _ in range(n):
        p = list(accumulate(p))
        assert p.pop() == 0
    while p and not p[-1]:
        p.pop()
    return p

def run():
    data = build()
    assert len(data)==1581 and sum(map(len,data.values()))==249061
    print("Rebuilt all 1581 numerators in this run.", flush=True)
    stats,by_size = Counter(),Counter()
    bad,negative = [],[]
    example = ((4,3,2,1),(3,2,2,2,1))

    def tally(C,kind,key,L):
        pos,minus = int(np.count_nonzero(C>0)),int(np.count_nonzero(C<0))
        zero,fail = np.all(C==0,axis=0),np.any(C<0,axis=0)
        stats[kind+"_Newton_positive"] += pos
        stats[kind+"_Newton_negative"] += minus
        stats[kind+"_Newton_zero"] += C.size-pos-minus
        stats[kind+"_chambers"] += zero.size
        stats[kind+"_identically_zero"] += int(np.count_nonzero(zero))
        stats[kind+"_positive_at_origin_and_certified"] += int(np.count_nonzero((C[0]>0)&~fail))
        stats[kind+"_failed"] += int(np.count_nonzero(fail))
        for loc in np.argwhere(fail):
            idx = tuple(map(int,loc))
            if len(bad)<5:
                bad.append((key,kind,L,idx,tuple(C[(slice(None),)+idx])))

    for ix,(key,B) in enumerate(data.items(),1):
        lam,mu = key
        n,L,H = sum(lam),max(j for i,j,z in B),max(i for i,j,z in B)
        by_size[n] += 1
        stats["max_L"] = max(stats["max_L"],L)
        stats["max_H"] = max(stats["max_H"],H)
        for k in range(1,L+1):
            p = quotient(B,n,k)
            stats["small_k_polys"] += 1
            stats["small_k_positive"] += sum(x>0 for x in p)
            stats["small_k_zero_through_degree"] += p.count(0)
            if min(p,default=0)<0:
                negative.extend((key,k,d,x) for d,x in enumerate(p) if x<0)
        F = np.empty((n,H+1,L),dtype=object)
        G = np.zeros((n,n,H+1),dtype=object)
        for w in range(n):
            k = L+1+w
            p = quotient(B,n,k)
            if min(p,default=0)<0:
                negative.extend((key,k,d,x) for d,x in enumerate(p) if x<0)
            pad = (H+1)*k-len(p)
            assert pad >= 0
            M = np.array(p+[0]*pad,dtype=object).reshape(H+1,k)
            F[w] = M[:,:L]
            for u in range(w+1):
                G[u,w-u] = M[:,L+u]

        fixed = []
        for a in range(n):
            fixed.append(F[0].copy())
            F = F[1:]-F[:-1]
        fixed = np.stack(fixed)
        tally(fixed,"fixed",key,L)

        mixed,orders = [],[]
        for a in range(n):
            row = G[0]
            for b in range(n-a):
                orders.append((a,b))
                mixed.append(row[0].copy())
                row = row[1:]-row[:-1]
            G = G[1:]-G[:-1]
        mixed = np.stack(mixed)
        tally(mixed,"mixed",key,L)
        assert not mixed[:,H].any(), ("fully activated tail",key)
        stats["identically_zero_tails"] += 1

        if key == example:
            h,K = 5,1009
            w = K-L-1
            print("Example:",key,"L,H",L,H)
            for label,C,d in (
                ("r=0",list(fixed[:,h,0]),h*K),
                ("r=k-1",[mixed[i,h] for i,(a,b) in enumerate(orders) if b==0],(h+1)*K-1)):
                value = sum(x*comb(w,a) for a,x in enumerate(C))
                direct = sum(z*comb(n-1+d-K*i-j,n-1) for i,j,z in B if K*i+j<=d)
                assert value == direct
                print(label,"Newton",C,"(k,d,coefficient)",(K,d,value))
        if ix%400 == 0:
            print("Processed",ix,"failed chambers",stats["fixed_failed"]+stats["mixed_failed"],
                  "negative values",len(negative),flush=True)

    print("Pairs by size:",sorted(by_size.items()))
    print("Statistics:",sorted(stats.items()))
    print("Negative actual coefficients:",len(negative),negative[:3])
    print("First failed certificates, if any:",bad)

run()
```
