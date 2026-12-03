```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations

def bits(a):
    while a:
        t = a & -a
        yield t.bit_length()-1
        a -= t

def mul(a,b):
    v = 0
    for i in bits(b):
        v ^= a << i
    return v

@lru_cache(None)
def dil(a,s):
    return sum(1 << (i*s) for i in bits(a))

def rev(a,n):
    assert a.bit_length() <= n
    return int(f"{a:0{n}b}"[::-1],2)

def divrem(a,b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length()-b.bit_length()
        a ^= b << j
        q |= 1 << j
    return q,a

@lru_cache(None)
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

def classes(W,u,r):
    U,R = dil(u,3),dil(r,3)
    nq = W+2-max(U.bit_length(),R.bit_length())
    rows = [0]*(2*W+1)
    for i in bits(mul(U,R)):
        for j in range(nq):
            rows[i+2*j] |= 1 << j
    eq = [v for i,v in enumerate(rows) if (i-W)%11]
    for g,t in ((R,(W+1)//2),(U,(W-1)//2)):
        eq.append(sum(1 << (t-i) for i in bits(g) if 0<=t-i<nq))
    base = {}
    for v in eq:
        while v:
            i = v.bit_length()-1
            if i not in base:
                base[i] = v
                break
            v ^= base[i]
    span = [0]
    for j in range(nq):
        if j not in base:
            v = 1 << j
            for i,row in sorted(base.items()):
                v |= ((v&row).bit_count()%2) << i
            span += [v^w for w in span]
    return {pull(oddpart(q)) for q in span if q}-{0}

def rebuild(k):
    ratios = [(1,5),(1,10),(2,5),(4,5),(5,1),(5,2),(5,4),(5,8),(8,5),(10,1)]
    if k==11:
        ratios += [(1,20),(5,16),(16,5),(20,1)]
    n,W = 2*k+2,6*k+5
    pairs = set()
    for u,r in ratios:
        d = max(u.bit_length(),r.bit_length())-1
        hs = classes(W,u,r)
        for m in range(d,(n-1)//2+1):
            ng = n-2*m
            for h in hs:
                nv = (ng-d-h.bit_length())//2+1
                if nv<=0:
                    continue
                for i in range(1,1<<nv):
                    K = mul(h,dil(i,2))
                    g = (mul(K,u),rev(mul(K,r),ng))
                    for f in range(1,1<<(m-d+1)):
                        a,b = mul(f,u),mul(f,r)
                        A = tuple(mul(s,dil(t,2)) for t in (a,rev(b,m+1)) for s in g)
                        B = tuple(mul(s,dil(t,2)) for t in (b,rev(a,m+1)) for s in g)
                        if all(all(V) and (V[0]|V[1]|V[2]|V[3])==(1<<n)-1 for V in (A,B)):
                            pairs.add((A,B))
    assert len(pairs)==8
    return sorted(pairs)

def lines(k,A,B,c):
    W = 6*k+5
    L,R = [{s*((-5+3*i)+c*(-3*k-2+3*j)) for i,row in enumerate(V) for j in bits(row)}
           for s,V in ((-1,A),(1,B))]
    C = sorted({x+c*z for x in range(-11,12,2) if x!=1
                for z in range(-W,W+1,2) if z!=1})
    D = -1-c
    layers = [(-1,L),(0,C),(1,R),(2,{D})]
    ts = {6*(a-b)//(yb-ya) for ii,(ya,F) in enumerate(layers)
          for yb,G in layers[ii+1:] for a in F for b in G}
    ts.add(6000)
    # A row gives the parity of the actual number of occupied levels,
    # for any subset of C. Keep just one normal per different row.
    rows = {}
    for t in sorted(ts,key=lambda t:(abs(t),t)):
        O = {6*v-t for v in L}|{6*v+t for v in R}|{6*D+2*t}
        v = (len(O)%2) | sum(1<<(i+1) for i,h in enumerate(C) if 6*h not in O)
        rows.setdefault(v,(t,O))
    return rows,C

def certificate(rows):
    if 1 in rows:
        return (1,)
    for a in rows:
        if (a^1) in rows:
            return (a,a^1)
    sums = {}
    for a,b in combinations(rows,2):
        v = a^b^1
        if v in rows:
            return (a,b,v)
        if v in sums:
            return (a,b,*sums[v])
        sums[a^b] = (a,b)
    base = {}
    keys = list(rows)
    for j,a in enumerate(keys):
        v,s = a,1<<j
        while v>1:
            i = v.bit_length()
            if i not in base:
                base[i] = (v,s)
                break
            w,r = base[i]
            v,s = v^w,s^r
        if v==1:
            return tuple(keys[i] for i in bits(s))

for k in (10,11):
    print("k",k,"outer columns are four z-index bitmasks, lowest x first",flush=True)
    for A,B in rebuild(k):
        found = []
        for c in (1,-1):
            rows,C = lines(k,A,B,c)
            cert = certificate(rows)
            if not cert:
                continue
            normals = [(Fraction(rows[v][0],6),rows[v][1]) for v in cert]
            # Verify the claimed odd sum directly on the empty middle and
            # every singleton. Contributions of distinct occupied middle
            # levels are additive because those levels are distinct.
            fixed = tuple(len(O) for b,O in normals)
            assert sum(fixed)%2
            assert all(sum(len(O|{6*h}) for b,O in normals)%2 for h in C)
            found.append((c,tuple(str(b) for b,O in normals),fixed))
        assert len(found)==1
        print("A/B",*(tuple(hex(v) for v in V) for V in (A,B)),
              "(c, b values, fixed level counts) =",found[0],flush=True)
```
