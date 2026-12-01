```python
from math import comb, factorial
from fractions import Fraction as Q
from collections import Counter
from itertools import permutations

# Condition on the r ordered clock readings after mapping exponentials of rate
# 1 to uniforms. Relative to r uniform clocks the density at positions p,r is
# proportional to (1-z_p)^u (1-z_r)^v. Each decreasing vector on the sorted
# readings is a nonnegative sum of initial-segment indicators. Thus every
# hyperplane contribution is a nonnegative combination of these K[c,k,l].
R = 18
width = (factorial(R)*2**R).bit_length()+2
mask = (1<<width)-1

def prefix(v):
    out = [0]
    for x in v:
        out.append(out[-1]+x)
    return out

def decode(a,d):
    row = []
    for _ in range(d+1):
        row.append(a&mask)
        a >>= width
    assert not a
    return tuple(row)

def rows(r):
    # For prefix permutations keep the rank of the last entry and whether
    # the last comparison ascends. A marked prefix is weighted by
    # sum_p binom(p-1,c-1) [pi(p)<=k]. Polynomial arithmetic is packed.
    un = ([1],[0])
    marks = {(c,k):([0],[0]) for c in range(2,r) for k in range(2)}
    for m in range(2,r+1):
        def parts(pair):
            D,A = pair
            return prefix(D),prefix([v+w for v,w in zip(D,A)])
        def extend(P,h):
            D,tot = P
            return tot[-1]-tot[h-1], D[h-1]<<width
        U = parts(un)
        ud,ua = map(list,zip(*(extend(U,h) for h in range(1,m+1))))
        new = {}
        for c in range(2,r):
            P = [parts(marks[c,k]) for k in range(m)]
            wt = comb(m-1,c-1) if m<r else 0
            for k in range(m+1):
                ds,asc = [],[]
                for h in range(1,m+1):
                    inside = h<=k
                    d,a = extend(P[k-inside],h)
                    ds.append(d+(wt*ud[h-1] if inside else 0))
                    asc.append(a+(wt*ua[h-1] if inside else 0))
                new[c,k] = ds,asc
        marks,un = new,(ud,ua)
    ret = {}
    for (c,k),(D,A) in marks.items():
        total = 0
        for ell,v in enumerate(D,1):
            total += v
            if total:
                ret[c,k,ell] = decode(total,(r-1)//2)
    return ret

def brute(r,c,k,ell):
    g = [0]*((r+1)//2)
    for pi in permutations(range(1,r+1)):
        asc = [pi[i]<pi[i+1] for i in range(r-1)]
        if asc[-1] or pi[-1]>ell or any(a and b for a,b in zip(asc,asc[1:])):
            continue
        g[sum(asc)] += sum(comb(p-1,c-1) for p in range(c,r) if pi[p-1]<=k)
    return tuple(g)

def ev(g,z):
    a,b = z.as_integer_ratio()
    val,scale = g[-1],1
    for v in reversed(g[:-1]):
        scale *= b
        val = b*0-a*val+scale*v
    return val

known = {
 5:["1/2"],6:["1/5"],7:["1/16","2/3"],8:["1/32","1/3"],
 9:["1/64","1/5","2"],10:["1/128","1/10","2/3"],
 11:["1/256","1/20","1/3","2"],12:["1/512","1/32","1/5","1"],
 13:["1/1024","1/48","1/8","1/2","3"],14:["1/2048","1/80","1/12","1/3","3/2"],
 15:["1/4096","1/120","1/18","1/5","2/3","4"]}
for r in range(5,R+1):
    K = rows(r)
    if r==5:
        for c in range(2,r):
            for k in range(1,r+1):
                for ell in range(1,r+1):
                    assert K.get((c,k,ell),(0,0,0)) == brute(r,c,k,ell)
    unique = set(K.values())
    grid = sorted({Q(j,8)*Q(2)**e for e in range(-r,6) for j in range(8,16)}
                  | set(map(Q,known.get(r,[]))))
    bands = []
    prev = 0
    for z in grid:
        s = 0
        for g in unique:
            v = ev(g,z)
            if not v:
                continue
            t = (v>0)-(v<0)
            if s and s!=t:
                s=0
                break
            s=t
        if s and s==prev:
            bands[-1][1].append(z)
        elif s:
            bands.append((s,[z]))
        prev = s
    found = []
    for s,zz in bands:
        if s==(-1)**(len(found)+1) and len(found)<(r-1)//2-1:
            found.append(min(zz,key=lambda q:(max(q.numerator,q.denominator),
                                               q.numerator+q.denominator)))
    print("r",r,"K nonzero/distinct",len(K),len(unique),"common threshold separators",
          list(map(str,found)),"full",len(found)==(r-1)//2-1,flush=True)
    if r in known:
        print("at previous separators: wrong sign counts on distinct K",
              [sum(ev(g,Q(z))*(-1)**j<0 for g in unique)
               for j,z in enumerate(known[r],1)],flush=True)
```
