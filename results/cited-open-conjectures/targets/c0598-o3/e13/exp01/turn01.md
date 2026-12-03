```python
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def append(A, m):
    b = 1 << len(A)
    return [a | (b if m >> i & 1 else 0) for i, a in enumerate(A)] + [m]

def path6(A):
    def grow(p, candidates):
        if len(p) == 6:
            return tuple(p)
        for v in bits(A[p[-1]] & candidates):
            ans = grow(p + [v], candidates & ~A[p[-1]] & ~(1 << v))
            if ans is not None:
                return ans
    for v in range(len(A)):
        ans = grow([v], ((1 << len(A)) - 1) ^ (1 << v))
        if ans is not None:
            return ans

for name, pins in [('empty',[42,64,164,146,137,0]), ('even',[42,85,242,489,0])]:
    A = [(1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6)]
    for m in pins:
        A = append(A,m)
    n = len(A)
    safe = ((1<<n)-1) & ~(6 | A[1] | A[2])
    traces = [m for m in range(1<<n) if path6(append(A,m)) is None]
    boundary = [m for m in traces if not (m & 6) and m & 8 and m & 32]
    reply = [m for m in boundary if not (m & 16)]
    print(name, 'safe pins', list(bits(safe)), 'traces', len(traces),
          'boundary/new replies to 4', len(boundary), len(reply))
    print('reply masks', reply)
    print('trace counts (sees zero, sees 4, sees 5)',
          sorted(Counter(tuple((m>>i)&1 for i in [n-1,4,5]) for m in traces).items()))
    print('zero connectors not seeing both 4,5',
          [m for m in traces if m>>(n-1) and m&48 != 48][:30])
    print('pin neighbor lists:', [list(bits(a)) for a in A])
```

