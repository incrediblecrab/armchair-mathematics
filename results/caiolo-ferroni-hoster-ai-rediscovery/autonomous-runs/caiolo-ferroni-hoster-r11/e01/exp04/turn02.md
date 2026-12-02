```python
from math import comb, factorial, prod

# Clear all flag denominators with D=|GL(6,q)|. Put
# N=q^7(1+t), K=N/(q(1+s)). For a matroid in the search,
# t=q^(n-7)-1 and s=q^(h-1)-1 are nonnegative.
# Test the whole half-line in t, not just its admissible powers.
ranks = [[i+1 for i in range(6) if m >> i & 1] for m in range(64)]
weights = [[0]*4 for _ in ranks]
for m in range(64):
    for s in range(32):
        c = 63 ^ s
        if not s & (s << 1) and m & c == m:
            weights[m][s.bit_count()] += (-1)**(c.bit_count()-m.bit_count())

def flag_table(q):
    p = [q**i for i in range(8)]
    D = prod(p[6]-p[i] for i in range(6))
    W = {}
    for m in range(1,64):
        rs = ranks[m]
        den = prod(p[b]-p[i] for a,b in zip([0]+rs,rs) for i in range(a,b))
        assert D % den == 0
        w = W.setdefault((rs[0],rs[-1]),[0]*4)
        for j in range(4):
            w[j] += (D//den)*weights[m][j]
    return p,D,W

def disc(a,b,c,d):
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def grid(q):
    p,D,W = flag_table(q)
    rows = []
    for t in range(25):
        N,L = p[7]*(1+t),p[6]*(1+t)
        A = [1]
        for j in range(6):
            A.append(A[-1]*(N-p[j]))
        U = [D*v for v in weights[0]]
        B = [[0]*4 for _ in range(7)]
        for (i,j),w in W.items():
            tail = A[j]//A[i]
            for a in range(4):
                B[i][a] += tail*w[a]
                U[a] += A[j]*w[a]
        row = []
        for s in range(25):
            C = 1+s
            g = [C**6*v for v in U]
            v = 1
            for i in range(1,7):
                v *= L-C*p[i-1]
                f = v*C**(6-i)
                for a in range(4):
                    g[a] -= f*B[i][a]
            if (q,t,s) == (2,0,0):
                assert g == [D*v for v in [615195,6600833,11353866,1747565]]
            row.append(disc(*g))
        rows.append(row)
    return rows

# Exact tensor interpolation to monomials in t and s.
def lagrange_matrix(m):
    cols = []
    for j in range(m+1):
        col = [(-1)**(m-j)*comb(m,j)]
        for k in range(m+1):
            if k != j:
                col = [a-k*b for a,b in zip([0]+col,col+[0])]
        cols.append(col)
    return list(zip(*cols))

M = lagrange_matrix(24)
fac = factorial(24)
def coeffs(row):
    return [sum(a*b for a,b in zip(w,row))//fac for w in M]

def slice_coeffs(q):
    rows = [coeffs(row) for row in grid(q)]
    return [v for col in zip(*rows) for v in coeffs(col)]  # index 25*sdeg+tdeg

# For a flag ending at j, D/den is polynomial in q: after factoring
# q^(15-binomial(j,2)), the quotient is a Gaussian multinomial
# times prod_{d=j+1}^6 (q^d-1). Its degree is 36-sum b*(b-a).
# Thus each scaled gamma entry has q-degree <=
# max_j (36+7j-j(j+1)/2)=57; the discriminant has degree <=228.
rows = []
for q in range(2,231):
    row = slice_coeffs(q)
    rows.append(row)
    if q in (2,3,7,32,128,230):
        print("q",q,"negative/zero monomial coefficients in (s,t):",
              sum(v<0 for v in row),sum(v==0 for v in row),flush=True)

# Expand each coefficient in binomial(q-2,d), nonnegative for integer q>=2.
# Check every coefficient, collecting enough diagnostics if this test fails.
pos = neg = zero = 0
bad = []
low_orders = []
const0 = rows[0][0]
for j,col in enumerate(zip(*rows)):
    v = list(col)
    nbad = 0
    for d in range(229):
        a = v[0]
        if a < 0:
            neg += 1
            nbad += 1
            if len(bad)<16:
                bad.append((j//25,j%25,d))
        elif a:
            pos += 1
        else:
            zero += 1
        v = [b-a for a,b in zip(v,v[1:])]
    if nbad:
        low_orders.append((j//25,j%25,nbad))
print("basis s^i t^j binomial(q-2,d): positive,zero,negative =",pos,zero,neg)
print("constant at (q,s,t)=(2,0,0):",const0)
print("first negative (i,j,d):",bad,"affected (i,j) count:",len(low_orders))
```
