```python
from math import factorial, prod

R = 32
N = 4*R + 2  # includes one extra shell to check the degree bounds
fact = [factorial(s) for s in range(N+1)]
fall = [[fact[s] // fact[s-h] for h in range(min(s, R)+1)] for s in range(N+1)]

def partitions(j, cap):
    if j == 0:
        yield ()
    else:
        for a in range(min(j, cap), 0, -1):
            for rest in partitions(j-a, a):
                yield (a,) + rest

# A[s][j] = P_{s,s-j}; impossible first-row lengths remain zero.
A = [[0]*(R+1) for _ in range(N+1)]
A[0][0] = 1
for j in range(R+1):
    for mu in partitions(j, j):
        ell = len(mu)
        width = mu[0] if mu else 0
        col = [sum(v > b for v in mu) for b in range(width)]
        H = prod(v-b + col[b]-a-1 for a,v in enumerate(mu) for b in range(v))
        offsets = tuple(a-v for a,v in enumerate(mu, 1))
        for k in range(max(width, 1), N-j+1):
            s = k+j
            # Hook dimension of (k,mu): s! prod_a(k+a-mu_a) / ((k+ell)! H_mu).
            f, rem = divmod(fall[s][j-ell] * prod(k+b for b in offsets), H)
            assert rem == 0
            A[s][j] += f*f

assert all(sum(A[s]) == fact[s] for s in range(R+2))
assert all(A[s][1] == (s-1)**2 for s in range(2, N+1))

def D(r, m, n):
    a,b,c,e = A[m-1],A[n+1],A[m],A[n]
    return sum(a[i]*b[r-i] - c[i]*e[r-i] for i in range(r+1))

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

assert D(2,5,5) == 41
names = ("mixed", "ray", "finite")
totals = {name:[0,0,0] for name in names}  # negative, zero, positive
global_min = {}
first_negative = {}
sample_negative = None
finite_zero_types = {}
degree_checks = [0,0]
passed = []

for r in range(2, R+1):
    h = 2*r
    signs = {name:[0,0,0] for name in names}
    local_min = {}

    def record(name, value, key):
        bucket = 1 + (value > 0) - (value < 0)
        signs[name][bucket] += 1
        if value < 0:
            first_negative.setdefault(name, (value,key))
        if value > 0:
            for store in (local_min, global_min):
                if name not in store or value < store[name][0]:
                    store[name] = (value,key)

    def sample(m,n):
        global sample_negative
        value = D(r,m,n)
        if value < 0 and sample_negative is None:
            sample_negative = (m,n,m+n-r,value)
        return value

    # Transform in g first, then in t. Include i+j=h only as a guard.
    rows = []
    for t in range(h+1):
        m = h+1+t
        rows.append(newton([sample(m,m+g) for g in range(h+1-t)]))
    small_table = []
    for j in range(h+1):
        column = newton([row[j] for row in rows[:h+1-j]])
        assert column[-1] == 0, (r,j,column[-1])
        degree_checks[0] += 1
        for i,v in enumerate(column[:-1]):
            record("mixed",v,(r,i,j))
        if r == 2 and j < h:
            small_table.append(column[:-1])
    if r == 2:
        print("r=2 mixed Newton columns (fixed g order, increasing t order):",small_table)

    for m in range(2,h+1):
        column = newton([sample(m,h+q) for q in range(h+1)])
        assert column[-1] == 0, (r,m,column[-1])
        degree_checks[1] += 1
        for k,v in enumerate(column[:-1]):
            record("ray",v,(r,m,k))
        for n in range(m,h):
            v = sample(m,n)
            d = m+n-r
            record("finite",v,(r,m,n,d))
            if v == 0:
                kind = "d<2" if d<2 else "d=2" if d==2 else "d>2"
                finite_zero_types[kind] = finite_zero_types.get(kind,0)+1
    for name in names:
        totals[name] = [a+b for a,b in zip(totals[name],signs[name])]
    if not any(signs[name][0] for name in names):
        passed.append(r)
    if r in (2,8,16,24,32) or r not in passed:
        print("r",r,"signs",signs,"min positive",local_min,flush=True)

print("certified deficits:",passed)
print("totals [negative,zero,positive]:",totals)
print("global positive minima with indices:",global_min)
print("direct zeros:",finite_zero_types,"vanishing degree guards [mixed,ray]:",degree_checks)
print("first negative by test:",first_negative,"first negative actual D:",sample_negative)
```
