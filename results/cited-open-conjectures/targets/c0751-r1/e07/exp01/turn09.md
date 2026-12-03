```python
from collections import Counter
from functools import lru_cache
from math import gcd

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

@lru_cache(None)
def oddpart(a):
    b = sum(1 << (i-1) for i in bits(a) if i%2)
    g = a
    while b:
        g,b = b,divrem(g,b)[1]
    return divrem(a,g)[0]

def qspace(W,u,r):
    R,U = dil(r,3),dil(u,3)
    nq = W+2-max(U.bit_length(),R.bit_length())
    eq = [0]*(2*W+1)
    for i in bits(mul(U,R)):
        for j in range(nq):
            eq[i+2*j] |= 1 << j
    rows = [v for i,v in enumerate(eq) if (i-W)%11]
    for f,t in ((R,(W+1)//2),(U,(W-1)//2)):
        rows.append(sum(1 << (t-i) for i in bits(f) if 0<=t-i<nq))
    base = {}
    for v in rows:
        while v:
            j = v.bit_length()-1
            if j not in base:
                base[j] = v
                break
            v ^= base[j]
    span = [0]
    for j in range(nq):
        if j in base:
            continue
        v = 1 << j
        for i,row in sorted(base.items()):
            v |= ((v&row).bit_count()%2) << i
        span += [v^w for w in span]
    return span[1:]

# Exact collision parameters for each pencil: t=6b is integral at
# every coincidence (the layer separations are 1,2,3). The unknowns
# here are occupied middle LEVELS, not the parity of their cell counts.
def pencil(k,A,B,c):
    def levels(V):
        return {(-5+3*i)+c*(-3*k-2+3*j) for i,v in enumerate(V) for j in bits(v)}
    L,R = {-v for v in levels(A)},levels(B)
    W = 6*k+5
    C = {x+c*z for x in range(-11,12,2) if x!=1
         for z in range(-W,W+1,2) if z!=1}
    D = -1-c
    layers = [(-1,L),(0,C),(1,R),(2,{D})]
    ts = {6*(a-b)//(yb-ya) for ii,(ya,F) in enumerate(layers)
          for yb,G in layers[ii+1:] for a in F for b in G}
    ts.add(max(ts)+1)
    vars = {6*v:1<<(i+1) for i,v in enumerate(sorted(C))}
    allvars = sum(vars.values())
    basis = {}
    for t in sorted(ts,key=lambda t:(t%6==0,-abs(t),t)):
        fixed = {6*v-t for v in L}|{6*v+t for v in R}|{6*D+2*t}
        row = (allvars ^ sum(vars.get(v,0) for v in fixed)) | (len(fixed)%2)
        while row>1:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
        if row==1:
            return False
    return True

# Rebuild from the complete ratio census of turn 8. Test the class
# of K(t^3) itself; do not commute oddpart with substitution.
ratios = {
    5: [],
    9: [(1,5),(1,10),(2,5),(4,5),(5,1),(5,2),(5,4),(5,8)],
    10: [(1,5),(1,10),(2,5),(4,5),(5,1),(5,2),(5,4),(5,8),(8,5),(10,1)],
    11: [(1,5),(1,10),(1,20),(2,5),(4,5),(5,1),(5,2),(5,4),(5,8),(5,16),
         (8,5),(10,1),(16,5),(20,1)]
}
for k in (5,9,10,11):
    n,W = 2*k+2,6*k+5
    cnt = Counter()
    pairs = set()
    for u,r in ratios[k]:
        d = max(u.bit_length(),r.bit_length())-1
        classes = {oddpart(q) for q in qspace(W,u,r)}
        for m in range(d,(n-1)//2+1):
            ng = n-2*m
            if ng<=d:
                continue
            ks = [K for K in range(1,1<<(ng-d)) if oddpart(dil(K,3)) in classes]
            for f in range(1,1<<(m-d+1)):
                a,b = mul(f,u),mul(f,r)
                c,h = rev(b,m+1),rev(a,m+1)
                for K in ks:
                    cnt["raw"] += 1
                    g0,g1 = mul(K,u),rev(mul(K,r),ng)
                    A = tuple(mul(g,dil(v,2)) for v in (a,c) for g in (g0,g1))
                    B = tuple(mul(g,dil(v,2)) for v in (b,h) for g in (g0,g1))
                    if not all(all(V) and (V[0]|V[1]|V[2]|V[3]) == (1<<n)-1
                               for V in (A,B)):
                        continue
                    cnt["full shadows"] += 1
                    pairs.add((A,B))
    assert cnt["raw"] == {5:0,9:50,10:244,11:7108}[k]
    outcomes = Counter()
    live = []
    for A,B in sorted(pairs):
        key = tuple(pencil(k,A,B,c) for c in (1,-1))
        outcomes[key] += 1
        if all(key):
            live.append((A,B))
    print("k",k,"factorizations",dict(cnt),"distinct full-shadow pairs",len(pairs),
          "pencil consistency (+,-)",dict(sorted(outcomes.items())),flush=True)
    print("joint survivors",len(live),"first six",
          [tuple(tuple(hex(v) for v in V) for V in pair) for pair in live[:6]],flush=True)
```
