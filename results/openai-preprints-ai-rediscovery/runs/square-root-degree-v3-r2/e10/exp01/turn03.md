```python
from fractions import Fraction
from math import comb

# Compute layer polynomials by one integer evaluation at a power of 2.
# Coefficients count inputs, so all are < the radix and unpack exactly.
tag = 0x3775f7e
row = [(tag >> j) & 1 for j in range(32)]
gate = row + [1-y for y in row[::-1]]
def outer_tables(gate):
    ar = len(gate).bit_length()-1
    def tab(i):
        T = [[[0]*(ar+1) for _ in range(2)] for _ in range(2)]
        for x,y in enumerate(gate):
            b = (x>>i)&1
            T[y][b][x.bit_count()-b] += 1
        return T
    tables = [tab(i) for i in range(ar)]
    return ar,tables

def cost_poly(H,n,shift):
    mask = (1<<shift)-1
    def cost_one(p):
        a = [(p>>(shift*k)) & mask for k in range(n+1)]
        assert (p>>(shift*(n+1))) == 0
        i,j = 0,n
        acc = 0
        left,right = a[:],a[:]
        while i<=n and j>=0:
            if not left[i]:
                i += 1
                continue
            if not right[j]:
                j -= 1
                continue
            take = min(left[i],right[j])
            acc += take*(n-i-j)**2
            left[i] -= take
            right[j] -= take
        return acc,sum(a)
    out = [cost_one(p) for p in H]
    assert sum(m for _,m in out) == 1<<n
    return sum(c for c,_ in out)

def iteration(gate,d,rmax):
    ar,tables = outer_tables(gate)
    # Group coordinates with the same marked layer polynomial, then group
    # marked input positions recursively (with multiplicities).
    types = []
    for T in tables:
        for j,(U,k) in enumerate(types):
            if T==U:
                types[j] = U,k+1
                break
        else:
            types.append((T,1))
    print("gate arity",ar,"marked orbit sizes",[k for _,k in types],flush=True)
    for r in range(1,rmax+1):
        n = ar**r
        shift = ((n+1+7)//8)*8
        X = 1<<shift
        H = (1,X)
        # One marked leaf deleted: pair of child class polynomials per bit.
        marked = [(((1,0),(0,1)),1)]
        for j in range(r):
            u,v = H
            M = [u**(ar-1-h)*v**h for h in range(ar)]
            nextmarked = []
            for T,k in types:
                P = [[sum(a*m for a,m in zip(T[y][b],M)) for b in (0,1)] for y in (0,1)]
                def subst(HH):
                    return tuple(p[0]*HH[0]+p[1]*HH[1] for p in P)
                for R,m in marked:
                    nextmarked.append((tuple(subst(Q) for Q in R),k*m))
                full = subst(H)
            H,marked = full,nextmarked
        N = cost_poly(H,n,shift)
        D = [(N-sum(cost_poly(Q,n-1,shift) for Q in R),m) for R,m in marked]
        tot = Fraction(sum(delta*m for delta,m in D),1<<n)
        ratio = tot/d**r
        print("r",r,"n",n,"degree cap",d**r,"B",float(Fraction(N,1<<n)),
              "Δ/d",float(ratio), "exact" ,ratio if r<=2 else "(large fraction)",flush=True)

iteration(gate,3,4)
iteration([int(x.bit_count()>=2) for x in range(8)],3,5)
```
