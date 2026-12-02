```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd
from operator import or_
from time import monotonic

def bits(x):
    while x:
        p = x & -x
        yield p.bit_length()-1
        x ^= p

def rot(x,t,n):
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

def classes(n):
    seen = set()
    for b in range(1,(1<<n)-1):
        if b in seen or b.bit_count()<4:
            continue
        orb = set()
        for u in range(1,n):
            if gcd(u,n)==1:
                a = sum(1 << (i*u % n) for i in bits(b))
                orb.update(rot(a,t,n) for t in range(n))
        seen.update(orb)
        h,a = min(((x & ~rot(x,1,n)).bit_count(),x) for x in orb)
        if 2 <= h <= 4:
            yield h,a

class Timeout(Exception):
    pass

def near(n,b,r,end):
    full = (1<<n)-1
    star = 1 << (n-b.bit_count())
    floor = (15*star+15)//16
    T = [rot(b,t,n) for t in range(n)]
    D = sorted({full^s for s in T})
    Z = {full}
    for d in D:
        Z.update([p&d for p in Z])
    C = sorted(Z-set(D)-{0,full},key=lambda p:(-p.bit_count(),p))
    W = [1<<p.bit_count() for p in C]
    S = [sum(1<<j for j,d in enumerate(D) if not p&~d) for p in C]
    @lru_cache(None)
    def cube(p):
        if not p:
            return 1
        a = p&-p
        z = cube(p^a)
        return z | (z<<a)
    Q = [cube(p) for p in C]
    @lru_cache(None)
    def adj(i):
        return sum(1<<j for j,p in enumerate(C)
                   if S[i]&S[j] and p&~C[i] and C[i]&~p)

    best = floor-1
    winner = None
    nodes = 0
    def dfs(path,common,members,count,cand,left):
        nonlocal nodes,best,winner
        nodes += 1
        if nodes%128==0 and monotonic()>=end:
            raise Timeout
        if not common and count>best:
            best,winner = count,path
            if count>=star:
                return True
        if not cand or not left:
            return False
        cov = members
        joint = common
        entries = []
        for j in bits(cand):
            joint &= S[j]
            cov |= Q[j]
            gain = (Q[j]&~members).bit_count()
            if gain:
                entries.append((gain,j))
        if joint or cov.bit_count()<=best:
            return False
        entries.sort(reverse=True)
        for k,(g,j) in enumerate(entries):
            if count+sum(z for z,_ in entries[k:k+left])<=best:
                break
            cand &= ~(1<<j)
            if dfs(path+(j,),common&S[j],members|Q[j],count+g,
                   cand&adj(j),left-1):
                return True
        return False

    for i,p in enumerate(C):
        if r*W[i]<=best:
            break
        if p!=min(rot(p,t,n) for t in range(n)):
            continue
        if monotonic()>=end:
            raise Timeout
        cand = adj(i) & sum(1<<j for j,w in enumerate(W) if w<=W[i])
        if dfs((i,),S[i],Q[i],W[i],cand,r-1):
            break
    if winner is None:
        return None,nodes
    M = [full^C[i] for i in winner]
    shrunk = [0]*len(M)
    rows = []
    for i,m in enumerate(M):
        row = []
        for j in range(i+1,len(M)):
            t = next(t for t,s in enumerate(T) if not s&~(m&M[j]))
            row.append(t)
            shrunk[i] |= T[t]
            shrunk[j] |= T[t]
        rows.append(row)
    N = sum((-1)**(a+1)*(1<<(n-reduce(or_,J,0).bit_count()))
            for a in range(1,len(M)+1) for J in combinations(shrunk,a))
    assert N>=best and not any(all(not s&~m for m in shrunk) for s in T)
    return (N,star,shrunk,rows),nodes

end = monotonic()+245
profiles = Counter()
ex = {}
for n in range(6,16):
    stats = Counter()
    for h,b in classes(n):
        if monotonic()>=end:
            break
        try:
            ans,nodes = near(n,b,13 if h==2 else 7,min(end,monotonic()+3))
        except Timeout:
            stats["timeout"] += 1
            continue
        stats["nodes"] += nodes
        if ans is None:
            stats["below_15/16"] += 1
            continue
        N,star,M,rows = ans
        ratio = Fraction(N,star)
        stats["tie" if N==star else "strict_near"] += 1
        profile = (str(ratio),len(M))
        profiles[profile] += 1
        if profile not in ex or N>star:
            cert = dict(n=n,B=list(bits(b)),M=[list(bits(m)) for m in M],
                        upper_rows=rows,N=N,star=star)
            assert sum(any(not m&~x for m in M) for x in range(1<<n))==N
            ex[profile] = cert
            if N>star:
                print("COUNTEREXAMPLE",cert,flush=True)
                raise SystemExit
    print("n",n,dict(stats),flush=True)
    if monotonic()>=end:
        break
print("counts by (N/star, generators of witness)",profiles)
for p in sorted(ex,key=lambda p:(-Fraction(p[0]),p[1]))[:12]:
    print(p,ex[p])
```
