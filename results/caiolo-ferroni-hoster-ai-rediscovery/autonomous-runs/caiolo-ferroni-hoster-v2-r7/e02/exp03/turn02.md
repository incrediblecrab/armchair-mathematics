```python
from math import prod
from functools import cache

# Use h=s-2 and v=Q-s^9. Both are nonnegative integers for the entire family.
# For each K endpoint, certify the signs of the quartic at three separators,
# its leading coefficient, and its value at zero in the binomial basis in h,v.

@cache
def weights(d):
    full = (1 << (d-1)) - 1
    w = [[0]*(d//2+1) for _ in range(full+1)]
    for S in range(full+1):
        if S & (S << 1):
            continue
        C = full ^ S
        I = C
        while True:
            w[I][S.bit_count()] += (-1)**(C.bit_count()-I.bit_count())
            if I == 0:
                break
            I = (I-1) & C
    return w

def gaussian_table(s):
    b = [[1]]
    for n in range(1, 9):
        b.append([1] + [b[n-1][i-1] + s**i*b[n-1][i]
                        for i in range(1,n)] + [1])
    return b

def group_by_last(d, b):
    # J_{d,k} = sum_i [k choose i]_s P_i, with P_0 the empty-flag term.
    p = [[0]*(d//2+1) for _ in range(d)]
    for mask, w in enumerate(weights(d)):
        i = mask.bit_length()
        inner, last = 1, i
        for j in range(i-1, 0, -1):
            if mask & (1 << (j-1)):
                inner *= b[last][j]
                last = j
        for a, val in enumerate(w):
            p[i][a] += inner*val
    return p

def signed_values(g, s):
    g = list(g) + [0]*(5-len(g))
    def ev(n, d):
        return sum(c*n**a*d**(4-a) for a,c in enumerate(g))
    return (g[4], -ev(-3*s,1), ev(-2*s,3), -ev(-s*s,3*(s+2)), g[0])

def differences(y):
    out = []
    while y:
        out.append(y[0])
        y = [b-a for a,b in zip(y,y[1:])]
    return out

def products(U, powers):
    f = [1]
    for sj in powers:
        f.append(f[-1]*(U-sj))
    return f

# With denominator D8 cleared, the degree in v is <=16. In s it is <=180:
# each inner flag has degree <=i(i-1)/2, D8/Di has degree 64-i^2,
# Q has degree 9, each homogenized evaluation costs <=8, and J88 before
# evaluation has degree <=28. Use extra degrees to check the implementation.
H, V = 182, 17
tables = [[[ ] for j in range(V+1)] for c in range(10)]
limits = [[] for _ in range(9)]

for h in range(H+1):
    s = h+2
    b = gaussian_table(s)
    groups = group_by_last(8,b)
    B = [sum(b[8][i]*groups[i][a] for i in range(8)) for a in range(5)]
    g7 = group_by_last(7,b)
    A = [sum(b[7][i]*g7[i][a] for i in range(7)) for a in range(4)]
    assert groups[7] == A + [0]
    Bval = signed_values(B,s)
    for col,val in zip(limits, (*signed_values(A,s)[1:], *Bval)):
        col.append(val)

    powers = [s**j for j in range(8)]
    D = [prod(s**i-powers[j] for j in range(i)) for i in range(9)]
    assert all(D[8] % di == 0 for di in D)
    scaled = [[u*(D[8]//D[i]) for u in signed_values(g,s)]
              for i,g in enumerate(groups)]

    samples = [[] for _ in range(10)]
    for v in range(V+1):
        Q = s**9 + v
        f, e = products(Q,powers), products(Q*Q,powers)
        L = [sum(f[i]*scaled[i][j] for i in range(8)) for j in range(5)]
        M = [sum(e[i]*scaled[i][j] for i in range(8)) for j in range(5)]
        p0 = [e[8]*bv-m for bv,m in zip(Bval,M)]
        p1 = [c+Q**8*(l-f[8]*bv) for c,l,bv in zip(p0,L,Bval)]
        for col,val in zip(samples,p0+p1):
            col.append(val)
    for c,col in enumerate(samples):
        for j,val in enumerate(differences(col)):
            tables[c][j].append(val)

names = ("leading", "minus_at_-3s", "plus_at_-2s/3",
         "minus_at_-s^2/(3(s+2))", "constant")
for c,table in enumerate(tables):
    coeff = {(i,j): val for j,col in enumerate(table)
             for i,val in enumerate(differences(col)) if val}
    assert all(i<=180 and j<=16 for i,j in coeff)
    neg = [(i,j) for (i,j),val in coeff.items() if val<0]
    print(("K=0","K=Q^8")[c//5], names[c%5], "support", len(coeff),
          "negative count", len(neg), "first negatives", neg[:4],
          "base positive", coeff.get((0,0),0)>0, flush=True)

for name,col in zip(["A "+x for x in names[1:]]+["B "+x for x in names], limits):
    z = differences(col)
    print("limiting pencil", name, "nonzero", sum(x!=0 for x in z),
          "negative", sum(x<0 for x in z), "value at s=2", z[0])
```
