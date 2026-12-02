```python
from itertools import product

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    r = 0
    while x:
        r ^= x
        x >>= 1
    return r

def rotations(x, n):
    m = (1 << n) - 1
    return [((x << j) & m) | (x >> (n-j)) for j in range(n)]

def T(r, n):
    # A forbidden cyclic factor ends at the first rank bit below the threshold.
    w = format(gray(r), f"0{n}b")
    forbidden = [w[:i] + str(1-int(w[i])) for i in range(n)
                 if r & (1 << (n-1-i))]
    states = sorted({""} | {s[:i] for s in forbidden for i in range(len(s))},
                    key=len)
    index = {s:i for i,s in enumerate(states)}
    go = []
    for s in states:
        row = []
        for c in "01":
            v = s+c
            if any(v.endswith(f) for f in forbidden):
                continue
            while v not in index:
                v = v[1:]
            row.append(index[v])
        go.append(row)
    # After n symbols the suffix state is determined by the symbols alone,
    # so each avoiding labeled cyclic word contributes one closed walk.
    trace = 0
    for start in range(len(states)):
        counts = [0]*len(states)
        counts[start] = 1
        for _ in range(n):
            new = [0]*len(states)
            for i,z in enumerate(counts):
                if z:
                    for j in go[i]:
                        new[j] += z
            counts = new
        trace += counts[start]
    return trace

for n in range(1,8):
    h = [0]*(1 << n)
    for x in range(1 << n):
        h[min(map(rank,rotations(x,n)))] += 1
    tail = 0
    for r in reversed(range(1 << n)):
        tail += h[r]
        assert T(r,n) == tail
print("Independent cyclic forbidden-factor trace validated for every threshold at n=1..7.")

U = "011101010111011101110111"
d = len(U)
for k in (3,5,7):
    n = k*d
    b = int(U*k,2)
    B = rank(b)
    br = rotations(b,n)
    flips = []
    for j in range(1,n+1):
        x = b ^ (1 << (n-j))
        r = rank(x)
        if 0 < r < B and r == min(map(rank,rotations(x,n))):
            flips.append((r,j,x))
    L,j,a = max(flips)
    ar = rotations(a,n)
    p = len(set(ar))
    A = min(map(rank,ar))
    tb,ta = T(B,n),T(A,n)
    distances = [(a^y).bit_count() for y in br]
    assert (L,j,A,min(map(rank,br)),p,ta-tb) == (A,2*d-1,L,B,n,n)
    assert distances == distances[:d]*k and distances[0] == min(distances) == 1
    print(dict(n=n,d=d,k=k,U=U,flip_from_left=j,largest_lower_flip_rank=L,
               rotation_minima=(A,B),predecessor_root=format(a,f"0{n}b")[:p],
               root_weight=a.bit_count(),period=p,
               T_A=ta,T_B=tb,T_difference=ta-tb,
               relative_distances_repeated_k_times=distances[:d]),flush=True)
```
