```python
from itertools import product
import numpy as np

# Three concentric cycles P,A,B, matching rungs P_i A_i and A_i B_i.
# Hub H=0 is joined to all P_i. Stellate each H P_i P_{i+1}.
# Each annulus independently uses the same eight cell types as in turn 1.
# Count labeled rung assignments, not extensions to stellation/path vertices.
abc = "rlSsEeOo"
bare = set("rl")
def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def run(n):
    Ps = [p for p in product((1,2,3), repeat=n)
          if p[:2] == (1,2) and all(p[i-1] != p[i] for i in range(n))]
    # H=0, P_0=1, P_1=2 is an exact S_3 symmetry normalization.
    L = 4**(2*n)
    idx = np.arange(L, dtype=np.uint32)
    P = [np.repeat(np.array(Ps,dtype=np.uint8)[:,i], L) for i in range(n)]
    A,B = [[np.tile(((idx >> (2*(2*i+k))) & 3).astype(np.uint8),len(Ps))
            for i in range(n)] for k in (0,1)]
    full = (1 << (L*len(Ps))) - 1
    def sees3(neighbors):
        # Four presence bits, one per color; clear its two lowest set bits.
        s = 1 << neighbors[0]
        for x in neighbors[1:]:
            s |= 1 << x
        t = s & (s-1)
        return pack((t & (t-1)) != 0)

    def cells(I,J):
        out = {}
        for i in range(n):
            j = (i+1)%n
            for g in abc:
                if g in bare:
                    out[i,g] = (full,full)
                    continue
                x,y,p,q = ((J[i],I[j],I[i],J[j]) if g.isupper()
                           else (I[i],J[j],J[i],I[j]))
                ok = (x!=p)&(x!=q)&(y!=p)&(y!=q)
                if g.lower()=="s":
                    ok &= x != y
                elif g.lower()=="e":
                    ok &= (p==q)|(x==y)
                else:
                    ok &= (p==q)|(x!=y)
                out[i,g] = pack(ok),pack(ok & (p!=q))
        return out
    inner,outer = cells(P,A),cells(A,B)

    atA,atB = {},{}
    for i in range(n):
        k,j = (i-1)%n,(i+1)%n
        for u,v in product("rl",repeat=2):
            atB[i,u,v] = sees3([A[i],B[k],B[j]] +
                                ([A[k]] if u=="l" else []) +
                                ([A[j]] if v=="r" else []))
            for s,t in product("rl",repeat=2):
                atA[i,s,t,u,v] = sees3([P[i],B[i],A[k],A[j]] +
                    ([P[k]] if s=="l" else []) + ([P[j]] if t=="r" else []) +
                    ([B[k]] if u=="r" else []) + ([B[j]] if v=="l" else []))

    def cellmask(table,w):
        t = d = full
        for i,g in enumerate(w):
            if g not in bare:
                a,b = table[i,g]
                t &= a
                d &= b
        return t,d
    outerwords = []
    for z in product(abc,repeat=n-2):
        w = "rl"+"".join(z)
        t,d = cellmask(outer,w)
        tests = []
        for i in range(n):
            if w[i-1] in bare and w[i] in bare:
                m = atB[i,w[i-1],w[i]]
                t &= m
                d &= m
                tests.append((i,w[i-1],w[i]))
        rotations = [i for i in range(1,n) if (w[i:]+w[:i]).startswith("rl")]
        outerwords.append((w,t,d,tests,rotations))

    num = zero = need_equal = 0
    best = eq_example = None
    for z in product(abc,repeat=n):
        u = "".join(z)
        a,b = cellmask(inner,u)
        for w,t,d,tests,rotations in outerwords:
            if all(g in bare for g in u+w):
                continue
            if any((w[i:]+w[:i],u[i:]+u[:i]) < (w,u) for i in rotations):
                continue
            f,distinct = a&t,b&d
            for i,s,h in tests:
                if u[i-1] in bare and u[i] in bare:
                    m = atA[i,u[i-1],u[i],s,h]
                    f &= m
                    distinct &= m
            num += 1
            count = 6*f.bit_count()
            zero += count==0
            if count and not distinct:
                need_equal += 1
                item = count,u,w
                if eq_example is None or item < eq_example:
                    eq_example = item
            item = count,u,w,6*distinct.bit_count()
            if best is None or item < best:
                best = item
    print("three-ring circumference",n,"cyclic word pairs",num,
          "UNSAT",zero,"SAT but equal poles necessary somewhere",need_equal,
          "minimum (count,inner,outer,all-distinct-poles count)",best,
          "smallest equal-pole rescue",eq_example,flush=True)

for n in (3,4):
    run(n)
```
