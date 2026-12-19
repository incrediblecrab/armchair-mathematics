```python
from fractions import Fraction as Q
from math import factorial, comb

bound = Q(89, 325)
N = 52
fac = [factorial(i) for i in range(N + 1)]
K = [(89*n - 1)//325 for n in range(N + 1)]
eligible = [((1 << (max(k, 0) + 1)) - 1) & ~3 for k in K]
clip = (1 << (K[-1] + 1)) - 1
even = [0]*(N + 1)
D = [[0]*(K[-1] + 1) for _ in even]

# Visit each cycle type once, in nondecreasing order of cycle length.
def visit(n, last, mult, parity, z, mask):
    if parity == 0:
        w = fac[n] // z
        even[n] += w
        missing = eligible[n] & ~mask
        while missing:
            bit = missing & -missing
            D[n][bit.bit_length()-1] += w
            missing -= bit
    for j in range(last, N-n+1):
        a = mult+1 if j == last else 1
        visit(n+j, j, a, parity ^ ((j-1) & 1), z*j*a,
              (mask | (mask << j)) & clip)

visit(0, 1, 0, 0, 1, 1)
assert all(2*even[n] == fac[n] for n in range(2, N+1))
rows = [(Q(D[n][k], even[n]), n, k)
        for n in range(5, N+1) for k in range(2, K[n]+1)]
control = Q(D[9][2], even[9])
assert control == Q(2789, 6480)
print("control", D[9][2], even[9], control)
print("exact scan", len(rows), "pairs, violations", sum(v < bound for v,n,k in rows))
for label, selected in (("all", rows), ("even n", [r for r in rows if not r[1]%2]),
                        ("odd n", [r for r in rows if r[1]%2])):
    v,n,k = min(selected)
    print(label, "minimum", n,k,v, "gap", v-bound, "counts", D[n][k], even[n])
print("minima for each k: (k,n,decimal)")
for k in range(2, K[-1]+1):
    v,n,_ = min(r for r in rows if r[2] == k)
    print(k,n,round(float(v),6))
for v,n,k in rows:
    if v < bound:
        print("COUNTEREXAMPLE", n,k,v,325*v.numerator-89*v.denominator)

# Test a uniform lower certificate for the SAME actions. Plant a fixed k-set,
# i.e. take uniform h in H=(S_k x S_b) intersect A_n, b=n-k. If X(h) counts
# fixed k-sets then delta=E_H[1-1/X]. Exchanging fixed subsets of size 1
# or 2 gives X >= 1 + f1*f2 + u1*u2, with u=binom(f,2)+t, where f,t
# are the numbers of 1- and 2-cycles on each side.
M, F, T = 14, 5, 3
B = M + F + 2*T  # one category represents every side of size >= B
L = [(Q(1), Q(0)), (Q(0), Q(0)), (Q(0), Q(0))]
for m in range(3, B+1):
    # No cycles of size 1 or 2: insert the last letter into an existing cycle
    # or put it in a new 3-cycle, which does not change parity.
    L.append(tuple(((m-1)*L[m-1][1-p] + L[m-3][p])/m for p in (0,1)))
c = min(x for row in L[M:M+3] for x in row)
# Since the recurrence is a convex combination, L[m][p]>=c for all m>=M.
print("tail base rows", L[M:M+3], "uniform c", c)
assert c > 0

def profile(s):
    out = []
    for f in range(F+1):
        for t in range(T+1):
            m = s-f-2*t
            if m < 0:
                continue
            z = factorial(f)*(2**t)*factorial(t)
            q = tuple((c if s == B else L[m][p ^ (t & 1)])/z for p in (0,1))
            if any(q):
                out.append((f, comb(f,2)+t, *q))
    return out

profiles = {s: profile(s) for s in range(2, B+1)}
def certificate(k,b):
    v = Q(0)
    for f,u,e,o in profiles[k]:
        for g,w,a,d in profiles[b]:
            y = f*g+u*w
            if y:
                v += 2*(e*a+o*d)*Q(y,1+y)
    return v

certs = [(certificate(k,b), k,b)
         for k in range(2,B+1) for b in range(k,B+1)
         if b == B or 325*k < 89*(k+b)]
print("category sentinel", B, "category pairs", len(certs))
v,k,b = min(certs)
print("minimum lower certificate", k,b,v, float(v), "gap", v-bound)
print("generic both-large lower certificate", certificate(B,B))
print("uncertified category pairs", [(k,b,str(v)) for v,k,b in certs if v < bound])
```
