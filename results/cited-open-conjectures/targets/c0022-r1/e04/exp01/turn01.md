```python
from fractions import Fraction as F
from collections import Counter
from itertools import accumulate
from math import comb, prod

# Each quotient is specified by B[0:m], C[0:m+1], with C[0]=0.
bases = {}
def add(name, B, C):
    B, C = tuple(B), (0, *C)
    assert len(B)+1 == len(C) and C[1] == 1
    bases.setdefault((B,C), name)

for m in range(4, 11):
    for q in range(3, 9):
        add(f"H({m},{q})", [(m-i)*(q-1) for i in range(m)], range(1,m+1))
    for n in range(2*m, 3*m+5):
        add(f"J({n},{m})", [(m-i)*(n-m-i) for i in range(m)],
            [i*i for i in range(1,m+1)])
    for n in (2*m, 2*m+1):
        add(f"halved cube {n}", [comb(n-2*i,2) for i in range(m)],
            [comb(2*i,2) for i in range(1,m+1)])
    for r in (2*m, 2*m+1):
        mult = 2 if r == 2*m else 1
        add(f"folded J({2*r},{r})", [(r-i)**2 for i in range(m)],
            [i*i for i in range(1,m)] + [mult*m*m])
        add(f"folded halved cube {2*r}", [comb(2*r-2*i,2) for i in range(m)],
            [comb(2*i,2) for i in range(1,m)] + [mult*comb(2*m,2)])
    add(f"folded cube {2*m+1}", [2*m+1-i for i in range(m)], range(1,m+1))
    add(f"Odd O_{m+1}", [m+1-(i+1)//2 for i in range(m)],
        [(i+1)//2 for i in range(1,m+1)])
    for q in (2,3):
        Q = lambda i: (q**i-1)//(q-1)
        for e in (1,2):
            if q**e*Q(m) <= 250:
                add(f"dual polar q={q},e={e},m={m}",
                    [q**e*(Q(m)-Q(i)) for i in range(m)], [Q(i) for i in range(1,m+1)])

for m in (4,6):
    for q in (2,3,4,5,7,8,9,11):
        add(f"flags generalized {m}-gon order {q}", [2*q]+[q]*(m-1), [1]*(m-1)+[2])
for s,t in ((2,4),(4,2),(8,64),(64,8)):
    add(f"points Ree-Tits octagon ({s},{t})", [s*(t+1)]+[s*t]*3,[1,1,1,t+1])
for name,B,C in [
    ("Coxeter",[3,2,2,1],[1,1,1,2]),
    ("Wells",[5,4,1,1],[1,1,4,5]),
    ("dodecahedron",[3,2,1,1,1],[1,1,1,2,3]),
    ("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3]),
    ("Ivanov-Ivanov-Faradzev",[7,6,4,4,4,1,1,1],[1,1,1,2,4,4,6,7]),
]:
    add(name,B,C)

stats = Counter()
by_family = Counter()
examples = []
unresolved = []
possible = []

def screen(name,B,C,K,d,t):
    m,k = len(B),B[0]
    odd = d%2
    # t=b_m=c_{m+1} for odd d; t=b_m=c_m for even d.
    c_mid = C[m] if odd else t
    if not (C[m-1] <= c_mid <= t <= B[m-1]) or t+c_mid > k:
        stats["nonmonotone/inadmissible"] += 1
        return
    if all(B[j]+C[j] == k for j in range(m)) and t+c_mid == k:
        stats["bipartite"] += 1
        return
    stats["screened"] += 1
    L = m+odd
    # Reflection splits the layer matrix. The strictly decreasing theta_1
    # sequence is antisymmetric, and theta_1 is the top antisymmetric root.
    a = [k-B[j]-C[j] for j in range(m)]
    if odd:
        a.append(k-C[m]-2*t)
    cross = [B[j-1]*C[j] for j in range(1,L)]
    bp = [1,*accumulate(B,lambda x,y:x*y)]
    def minors(z,s):
        p = [1,z-s*a[0]]
        for j in range(1,L):
            p.append((z-s*a[j])*p[-1]-s*s*cross[j-1]*p[-2])
        return p
    def cosines(p,s):
        return [F(p[j],s**j*bp[j]) for j in range(L)]
    # For x above all proper leading-block roots, each proper monic
    # minor is positive and increasing: its roots are real and below x.
    lo,hi,s = 0,k,1
    for bit in range(1,151):
        z,s = lo+hi,2*s
        p = minors(z,s)
        proper = min(p[:-1]) > 0
        exact = proper and p[-1] == 0
        if exact:
            lo=hi=z
        elif proper and p[-1] > 0:
            lo,hi=2*lo,z
        else:
            lo,hi=z,2*hi
        if not exact and bit not in (36,72,112,150):
            continue
        pl,ph = minors(lo,s),minors(hi,s)
        if min(pl[:-1]) <= 0:
            continue
        low,high = cosines(pl,s),cosines(ph,s)
        signs = []
        for i in range(m+1,d-1):
            j = d-i
            row = []
            for h in (d-1,d):
                v = d-h
                dl = i*i*(1+low[v])-h*h*(1+high[j])
                dh = i*i*(1+high[v])-h*h*(1+low[j])
                row.append(1 if dl>0 else -1 if dh<0 else 0 if dl==dh==0 else None)
            signs.append((i,*row))
        if any(None in row for row in signs):
            if exact or bit==150:
                unresolved.append((name,d,t,signs))
                return
            continue
        wins = [i for i,x,y in signs if x==y==1]
        if wins:
            # Integral multiplicity of theta_1 is necessary even if all
            # score signs pass. Paired layers cancel the factor of two.
            ml = F(sum(K),sum(K[j]*high[j]**2 for j in range(L)))
            mh = F(sum(K),sum(K[j]*low[j]**2 for j in range(L)))
            if mh-ml > F(1,10000) and bit < 150 and not exact:
                continue
            family = name.split()[0].split("(")[0]
            by_family[family] += 1
            if len(examples)<8:
                examples.append((name,d,t,wins,ml.__ceil__(),mh.__floor__()))
            if ml.__ceil__() <= mh.__floor__():
                possible.append((name,d,t,wins,ml.__ceil__(),mh.__floor__(),B,C))
            else:
                stats["winning arrays excluded by multiplicity"] += 1
        stats["arrays with simultaneous win"] += bool(wins)
        stats["interior indices"] += len(signs)
        for _,x,y in signs:
            stats[f"D signs {(x,y)}"] += 1
        return
    unresolved.append((name,d,t,"root isolation"))

for (B,C),name in bases.items():
    m,k = len(B),B[0]
    K = [1]
    for j in range(1,m+1):
        n = K[-1]*B[j-1]
        assert n%C[j]==0,(name,j)
        K.append(n//C[j])
    if C[m]%2==0:
        screen(name,B,C,K,2*m,C[m]//2)
    for t in range(1,k-C[m]+1):
        screen(name,B,C,K,2*m+1,t)

print("Distinct realized quotient arrays:",len(bases))
print("Counts:",dict(stats))
print("Formal winning arrays by base family:",dict(by_family))
print("Examples (base,d,t,winning indices,ceil lower multiplicity,floor upper):",examples)
print("Winning arrays not excluded by multiplicity:",len(possible),possible[:25])
print("Undecided signs:",len(unresolved),unresolved[:8])
```
