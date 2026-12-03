```python
# Encode a polynomial by storing its F4 coefficient of z^i in bits 2i,2i+1.
# Field elements 0,1,2,3 mean 0,1,a,a+1 with a^2=a+1.
M = (4**64 - 1) // 3
def scale(p, c):
    if c == 1:
        return p
    lo, hi = p & M, (p >> 1) & M
    ap = hi | ((lo ^ hi) << 1)
    return ap if c == 2 else ap ^ p

def extend(mat, c):
    A, B, C, D = mat
    return (A << 2) ^ scale(C, c), (B << 2) ^ scale(D, c), A, B

def trace_pair(mat):
    A, B, C, D = mat
    return A ^ D, (A << 2) ^ C ^ B

P = [1, 4]
for _ in range(32):
    P.append((P[-1] << 2) ^ P[-2])

def find(width):
    n = max(4, width + 1)
    target = P[n-4] << 8, P[n-3] << 8
    word = [0] * width
    count, first = 0, None

    def visit(i, mat):
        nonlocal count, first
        if i == width:
            u, v = trace_pair(mat)
            for _ in range(n - width):
                u, v = v, (v << 2) ^ u
            if (u, v) == target:
                count += 1
                if first is None:
                    first = tuple(word)
            return
        for c in ((2, 3) if i == 0 or i == width-1 else (1, 2, 3)):
            word[i] = c
            visit(i+1, extend(mat, c))
    visit(0, (1, 0, 0, 1))
    return count, first, n, target

def terms(p):
    return [(i, (p >> (2*i)) & 3) for i in range(p.bit_length()//2+1)
            if (p >> (2*i)) & 3]

def graph_check(c, k):
    n = len(c)
    mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    inv = (None,1,3,2)
    w = [1]
    for x in c[:-1]:
        w.append(inv[mul[x][w[-1]]])
    h = inv[mul[c[-1]][mul[w[-1]][w[0]]]]
    increments = w + [mul[h if j % 2 == 0 else inv[h]][a]
                      for j, a in enumerate(w)]
    zero = (0,) * (k+1)
    l = r = zero
    left, right = set(), set()
    residuals = 0
    for j, d in enumerate(increments):
        if j % 2 == 0:
            l = [l[0] ^ d] + [0]*k
        else:
            r = [r[0] ^ d] + [0]*k
        for i in range(2,k+1):
            rhs = mul[r[0]][l[i-2]] if i % 4 >= 2 else mul[l[0]][r[i-2]]
            if j % 2 == 0:
                l[i] = rhs ^ r[i]
                if i == 2:
                    l[1] = l[2]
            else:
                r[i] = rhs ^ l[i]
        l, r = tuple(l), tuple(r)
        (left if j % 2 == 0 else right).add(l if j % 2 == 0 else r)
        for i in range(2,k+1):
            rhs = mul[r[0]][l[i-2]] if i % 4 >= 2 else mul[l[0]][r[i-2]]
            residuals += (l[i] ^ r[i]) != rhs
        assert l[1] == l[2] and r[1] == 0
    print("k,closed edge,distinct L/R,nonzero (1) residuals:",
          k, (l,r) == (zero,zero), len(left), len(right), residuals)
    print("increments:", "".join(map(str,increments)))

for b in range(1, 15):
    count, block, n, target = find(b)
    print("width/hits:", b, count, flush=True)
    if count:
        print("first block:", block)
        print("base lengths and nonzero (degree,coefficient) pairs:",
              n, terms(target[0]), n+1, terms(target[1]))
        c = block + (1,) * (19-b)
        mat = (1,0,0,1)
        for x in c:
            mat = extend(mat,x)
        print("N=19 Q terms:", terms(trace_pair(mat)[0]))
        for k in (33,34):
            graph_check(c,k)
        break
```
