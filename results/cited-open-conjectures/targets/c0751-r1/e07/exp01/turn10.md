```python
from collections import Counter
from functools import lru_cache
from itertools import combinations

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

def mul(a,b):
    v = 0
    for j in bits(b):
        v ^= a << j
    return v

def rev(a,n):
    assert a.bit_length() <= n
    return int(f"{a:0{n}b}"[::-1],2)

@lru_cache(None)
def dil(a,s):
    return sum(1 << (i*s) for i in bits(a))

def divrem(a,b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length()-b.bit_length()
        a ^= b << j
        q |= 1 << j
    return q,a

def oddpart(a):
    g = a
    b = sum(1 << (i-1) for i in bits(a) if i%2)
    while b:
        g,b = b,divrem(g,b)[1]
    return divrem(a,g)[0]

def pull(h):
    e = int(not h&1)
    if any(i%3 for i in bits(h>>e)):
        return 0
    return sum(1 << (i//3+e) for i in bits(h>>e))

def qclasses(W,u,r):
    U,R = dil(u,3),dil(r,3)
    nq = W+2-max(U.bit_length(),R.bit_length())
    rows = [0]*(2*W+1)
    for i in bits(mul(U,R)):
        for j in range(nq):
            rows[i+2*j] |= 1 << j
    eq = [v for i,v in enumerate(rows) if (i-W)%11]
    for g,t in ((R,(W+1)//2),(U,(W-1)//2)):
        eq.append(sum(1 << (t-i) for i in bits(g) if 0<=t-i<nq))
    b = {}
    for v in eq:
        while v:
            j = v.bit_length()-1
            if j not in b:
                b[j] = v
                break
            v ^= b[j]
    span = [0]
    for j in range(nq):
        if j not in b:
            v = 1 << j
            for i,row in sorted(b.items()):
                v |= ((v&row).bit_count()%2) << i
            span += [v^w for w in span]
    return {oddpart(q) for q in span if q}

def rebuild(k,ratios):
    n,W = 2*k+2,6*k+5
    pairs = set()
    raw = 0
    for u,r in ratios:
        d = max(u.bit_length(),r.bit_length())-1
        qc = qclasses(W,u,r)
        hs = {pull(h) for h in qc}-{0}
        for m in range(d,(n-1)//2+1):
            ng = n-2*m
            ks = set()
            for h in hs:
                nv = (ng-d-h.bit_length())//2+1
                if nv>0:
                    ks.update(mul(h,dil(v,2)) for v in range(1,1<<nv))
            for K in ks:
                assert oddpart(dil(K,3)) in qc
                g0,g1 = mul(K,u),rev(mul(K,r),ng)
                for f in range(1,1<<(m-d+1)):
                    raw += 1
                    a,b = mul(f,u),mul(f,r)
                    A = tuple(mul(g,dil(t,2)) for t in (a,rev(b,m+1)) for g in (g0,g1))
                    B = tuple(mul(g,dil(t,2)) for t in (b,rev(a,m+1)) for g in (g0,g1))
                    if all(all(V) and (V[0]|V[1]|V[2]|V[3])==(1<<n)-1 for V in (A,B)):
                        pairs.add((A,B))
    assert (raw,len(pairs)) == {10:(244,8),11:(7108,8)}[k]
    return sorted(pairs)

def fixed_points(k,A,B):
    return [(s*(-5+3*i),s,s*(-3*k-2+3*j))
            for s,V in ((-1,A),(1,B)) for i,row in enumerate(V) for j in bits(row)] + [(-1,2,-1)]

def pencil_witness(P):
    # For b=t/2, t odd, the apex level is odd, the middle levels
    # are even, and the two outer layers have half-integral levels.
    # Thus only L--R coincidences change the count from b=1000.
    out = []
    for c in (1,-1):
        L = {x+c*z for x,y,z in P if y==-1}
        R = {x+c*z for x,y,z in P if y==1}
        lost = Counter(l-r for l in L for r in R)
        for t,loss in lost.items():
            if t%2 and loss%2:
                out.append((abs(t),c,t,loss))
    return min(out)[1:] if out else None

def joint_line_test(k,P):
    W = 6*k+5
    middle = [(x,z) for x in range(-11,12,2) if x!=1
              for z in range(-W,W+1,2) if z!=1]
    # d=(6*dx/dy,6*dz/dy). Bit zero is the RHS. Eliminate
    # even |S| from each line equation, leaving bits precisely
    # for middle cells whose line hits at least one fixed point.
    rows = {}
    for i,(mx,mz) in enumerate(middle,1):
        bit = 1 << i
        for x,y,z in P:
            s = 6//y
            d = (s*(x-mx),s*(z-mz))
            rows[d] = rows.get(d,0) | bit
    fixed_dirs = {((6//(v-y))*(u-x),(6//(v-y))*(w-z))
                  for (x,y,z),(u,v,w) in combinations(P,2) if y!=v}
    for a,b in fixed_dirs:
        I = {(6*x-y*a,6*z-y*b) for x,y,z in P}
        d = (a,b)
        rows[d] = rows.get(d,0) | ((len(P)-len(I))%2)
    # Directions omitted here have |S| occupied lines. This is the
    # complete nonhorizontal test, even allowing an empty middle mask.
    eq = [((1<<(len(middle)+1))-2) | (len(P)%2), *rows.values()]
    base = {}
    for row in eq:
        while row:
            j = row.bit_length()-1
            if j not in base:
                base[j] = row
                break
            row ^= base[j]
    return len(rows),len(base)-(0 in base),len(base)

small = [(1,5),(1,10),(2,5),(4,5),(5,1),(5,2),(5,4),(5,8),(8,5),(10,1)]
for k,rs in ((10,small),(11,small+[(1,20),(5,16),(16,5),(20,1)])):
    stats,wits = Counter(),Counter()
    for A,B in rebuild(k,rs):
        P = fixed_points(k,A,B)
        stats[joint_line_test(k,P)] += 1
        wits[pencil_witness(P)] += 1
    print("k",k,"(number of secant slopes, coefficient rank, augmented rank): multiplicity",
          sorted(stats.items()),flush=True)
    print("k",k,"(c,t,exact level loss from b=1000 to b=t/2): multiplicity",
          list(wits.items()),flush=True)
```
