```python
from collections import defaultdict
from functools import cache
from itertools import product

N = 45
bit = [0] + [1 << (6*(j-1)) for j in range(1, N+1)]
p = [1] + [0]*N
for j in range(1, N+1):
    for n in range(j, N+1):
        p[n] += p[n-j]

def tree(r, t, s, L=0):
    parent = [-1, 0, 1, 1, 1]  # 0=u, 1=v, 2=w, 3 and 4 are leaves at v
    for start, length in ((0,r), (2,t), (2,s), (0,L)):
        x = start
        for _ in range(length):
            parent.append(x)
            x = len(parent)-1
    return parent

# For each open size d and closed type mu retain an actual core cut mask.
def profiles(parent):
    D = [{(1,0): 0} for _ in parent]
    for j in range(len(parent)-1, 0, -1):
        a = parent[j]
        E = {}
        edge = 1 << (j-1)
        for (d,mu), m1 in D[a].items():
            for (h,nu), m2 in D[j].items():
                m = m1 | m2
                E.setdefault((d+h, mu+nu), m)
                E.setdefault((d, mu+nu+bit[h]), m | edge)
        D[a] = E
    return D[0]

# Theorem 4.1: weights -2 for even blocks, h*z for odd h>=3,
# zero for singleton blocks, z^2=0, and a final global sign.
def coefficient(parent):
    D = [{1:(1,0)} for _ in parent]
    for j in range(len(parent)-1, 0, -1):
        a = parent[j]
        E = defaultdict(lambda: [0,0])
        for d,(f,g) in D[a].items():
            for h,(v,w) in D[j].items():
                A, B = f*v, f*w + g*v
                E[d+h][0] += A
                E[d+h][1] += B
                if h % 2 == 0:
                    E[d][0] -= 2*A
                    E[d][1] -= 2*B
                elif h >= 3:
                    E[d][1] += h*A
        D[a] = E
    odd = sum(h*f for h,(f,g) in D[0].items() if h % 2 and h >= 3)
    even = sum(-2*g for h,(f,g) in D[0].items() if h % 2 == 0)
    return (-1)**((len(parent)-3)//2) * (odd+even)

@cache
def simple_types(n):
    rows = []
    for a in range(2,n+1):
        if n % a == 0:
            rows.append(((a,n//a),))
        for b in range(a+1,n+1):
            for i in range(1,(n-b)//a+1):
                rest = n-i*a
                if rest % b == 0:
                    rows.append(((a,i),(b,rest//b)))
    rows.sort(key=lambda row: (len(row), sum(i for a,i in row), row))
    return [(sum(i*bit[a] for a,i in row), row) for row in rows]

def sweep(r,t,s):
    parent = tree(r,t,s)
    m = len(parent)
    P = profiles(parent)
    W = []
    results = []
    for L in range(N-m+1):
        # Either all extension vertices join u's block, or the terminal
        # component is a path of size j, detached from an (L-j)-extension.
        types = {mu+bit[d+L] for d,mu in P}
        for j in range(1,L+1):
            types.update(x+bit[j] for x in W[L-j])
        W.append(types)
        if L == 0 or L % 2:
            continue
        n = m+L
        c = coefficient(tree(r,t,s,L))
        assert c == 2*(L+t-r-s)-1
        if c < 0:
            continue
        misses = p[n]-len(types)
        example = next((row for enc,row in simple_types(n) if enc not in types), None)
        results.append((L,n,c,misses,example))
        if (L,r,t,s) == (20,3,2,7):
            assert len(P) == 762 and misses == 34
            assert bit[2]+5*bit[7] not in types
    return results

all_cases = []
for r,t,s in product((3,5),(2,4),(5,7,9)):
    rows = sweep(r,t,s)
    all_cases.extend((L,r,t,s,n,c,miss,ex) for L,n,c,miss,ex in rows)
    print(f"r,t,s={r,t,s}; (L, missing):",
          [(L,miss) for L,n,c,miss,ex in rows], flush=True)

wins = [row[:7] for row in all_cases if row[6] == 0]
print("Nonnegative-coefficient cases:", len(all_cases), "CPET hits:", wins)
print("Closest failures (L,r,t,s,n,coefficient,missing,absent type as (size,count)):")
for row in sorted((x for x in all_cases if x[6]), key=lambda x:(x[6],x[4],x[:4]))[:8]:
    print(row)
print("Failures certified by a type with <=2 distinct part sizes and no ones:",
      sum(x[7] is not None for x in all_cases), "of", len(all_cases)-len(wins))
```
