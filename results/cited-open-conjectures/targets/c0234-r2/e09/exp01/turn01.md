```python
from itertools import combinations_with_replacement

# F4 = F2[a]/(a^2+a+1), with 2=a, 3=a+1. Addition is XOR.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (None,1,3,2)

# Pack coefficient [z^j] into bits 2j and 2j+1.
low = sum(1 << (2*j) for j in range(38))
def twice(p):
    u, v = p & low, (p >> 1) & low
    return v | ((u ^ v) << 1)

def scale(c, p):
    if c == 1:
        return p
    ap = twice(p)
    return ap if c == 2 else p ^ ap

def trace(word):
    A,B,C,D = 1,0,0,1
    for c in word:
        A,B,C,D = (A << 2) ^ B, scale(c,A), (C << 2) ^ D, scale(c,C)
    return A ^ D

def monomial(n):
    return 1 << (2*n)

# Share transfer-matrix products between all prefixes; fix the final weight to 1.
def seeds(prefix=(), A=1, B=0, C=0, D=1):
    A1, C1 = (A << 2) ^ B, (C << 2) ^ D
    if len(prefix) == 12:
        if A1 ^ C == monomial(13):
            yield prefix + (1,)
        return
    aA, aC = twice(A), twice(C)
    for c, B1, D1 in ((1,A,C), (2,aA,aC), (3,A^aA,C^aC)):
        yield from seeds(prefix+(c,), A1,B1,C1,D1)

# Gap i is immediately AFTER weight i, indexed from 1, including gap 13.
def pad(word, i, j, h):
    out = []
    for t, c in enumerate(word, 1):
        out.append(c)
        out.extend([1] * (h * ((t == i) + (t == j))))
    return tuple(out)

words = list(seeds())
assert len(words) == 286 and all(trace(w) == monomial(13) for w in words)
gaps = list(combinations_with_replacement(range(1,14), 2))
at21 = [(w,i,j) for w in words for i,j in gaps
        if trace(pad(w,i,j,4)) == monomial(21)]
at37 = [(w,i,j) for w,i,j in at21
        if trace(pad(w,i,j,12)) == monomial(37)]
print("normalized words tested:", 3**12, "seeds:", len(words),
      "seed/gap pairs tested:", len(words)*len(gaps))
for n, hits in ((21,at21),(37,at37)):
    print("n:", n, "surviving pairs:", len(hits), "distinct seeds:",
          len({w for w,i,j in hits}), "same-gap hits:", sum(i==j for w,i,j in hits))

def increments(c):
    w = [1]
    for v in c[:-1]:
        w.append(inv[M[v][w[-1]]])
    gamma = inv[M[c[-1]][M[w[-1]][w[0]]]]
    return gamma, w + [M[gamma if j%2 == 0 else inv[gamma]][v]
                       for j,v in enumerate(w)]

def direct(k, inc):
    zero = (0,)*(k+1)
    l = r = zero
    vertices = []
    for j,d in enumerate(inc):
        if j%2 == 0:
            l = [l[0]^d] + [0]*k
            for i in range(2,k+1):
                rhs = M[r[0]][l[i-2]] if i%4 in (2,3) else M[l[0]][r[i-2]]
                l[i] = r[i] ^ rhs
                if i == 2:
                    l[1] = l[2]
            l = tuple(l)
            vertices.append(l)
        else:
            r = [r[0]^d] + [0]*k
            for i in range(2,k+1):
                rhs = M[r[0]][l[i-2]] if i%4 in (2,3) else M[l[0]][r[i-2]]
                r[i] = l[i] ^ rhs
            r = tuple(r)
            vertices.append(r)

    closed = l == r == zero
    L, R = vertices[::2], vertices[1::2]
    assert all(v[1]==v[2] for v in L) and all(v[1]==0 for v in R)
    bad = checked = 0
    for j,right in enumerate(R):
        for left in (L[j], L[(j+1)%len(L)]):
            for i in range(2,k+1):
                rhs = (M[right[0]][left[i-2]] if i%4 in (2,3)
                       else M[left[0]][right[i-2]])
                bad += (left[i] ^ right[i]) != rhs
                checked += 1
    print("k:", k, "zero edge restored:", closed, "distinct L/R:",
          len(set(L)), len(set(R)), "nonzero residuals / checked:", bad, "/", checked)
    assert closed and len(set(L)) == len(set(R)) == 37 and bad == 0

if at37:
    w,i,j = at37[0]
    print("seed:", w, "1-based gaps after weights:", i,j)
    for h in (0,4,12):
        c = pad(w,i,j,h)
        q = trace(c)
        print("h:", h, "nonzero trace coefficients (degree, field code):",
              [(d,(q>>(2*d))&3) for d in range(len(c)+1) if (q>>(2*d))&3])
    gamma, inc = increments(c)
    print("n=37 weights:", ''.join(map(str,c)), "gamma:", gamma)
    print("74 color increments, left first:", ''.join(map(str,inc)))
    direct(70, inc)
    direct(69, inc)
```
