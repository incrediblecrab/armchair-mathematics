```python
from math import comb, factorial
from time import monotonic

# Test every lower-half site, not just selected rational slopes, across
# consecutive rows starting with the first unresolved whole-row size.
ns = range(401, 433)
N, J = max(ns), 9
H = N//2 + J + 1
T = N + H
start = monotonic()

def weights(n):
    w = [factorial(n)]
    for i in range(1, n+1):
        w.append(w[-1]*(n-i+1)//(i*i))
    return w

W = {n: weights(n) for n in [8, *ns]}
P = {n: [0] for n in W}
sq, diff = [], []
for d in range(T+1):
    c = [1]
    for i in range(1, d+1):
        c.append(c[-1]*(d+1-i)//i)
    sq.append([v*v for v in c])
    diff.append([(c[i] - (c[i-1] if i else 0))**2 for i in range(d//2+1)])

# Normalize the log's Gessel/Toda recurrence by G_h=exp(-x)D_h.
# G_{h+1}G_{h-1}=G_h^2+G_h(G_h'+xG_h'')-x(G_h')^2.
# Arrays store (d!)^2[x^d]G_h; degrees 1 through h vanish.
old = [1]
for d in range(1, T+1):
    old.append(-d*old[-1])
cur = [1, 0]
for d in range(1, T):
    cur.append(-2*d*cur[-1]-d*d*cur[-2])

for h in range(1, H+1):
    v = [cur[i]-old[i] for i in range(h, N+1)]
    for n,w in W.items():
        end = 8 if n == 8 else n//2+J+1
        if h <= end:
            p = sum(a*b for a,b in zip(w[h:], v))
            assert 0 < p <= w[0], (n,h)
            P[n].append(p)
    if h == H:
        break
    nxt = [1]+[0]*(h+1)
    for d in range(h+2, len(cur)-1):
        s, e = sq[d], diff[d]
        z = 2*cur[d]+cur[d+1]-old[d]
        z += 2*sum(s[i]*cur[i]*cur[d-i] for i in range(h+1,(d+1)//2))
        if d%2 == 0 and d//2 > h:
            z += s[d//2]*cur[d//2]**2
        z += sum(e[i]*cur[i]*cur[d+1-i] for i in range(h+1,d//2+1))
        z -= sum(s[i]*old[i]*nxt[d-i] for i in range(h,d-h-1))
        nxt.append(z)
    old,cur = cur,nxt
    if h%60 == 0:
        print("Gessel determinant", h, "seconds", round(monotonic()-start,1), flush=True)

assert P[8] == [0,1,1429,14337,17557,6105,841,49,1]
for n in ns:
    assert P[n][1] == 1 and P[n][2] == comb(2*n,n)//(n+1)-1
print("n first_common_R previous_(k,floor_micro_rho) stopping_(k,floor_micro_rho)",
      flush=True)

def negative(n,k,j,x):
    print("EXACT NEGATIVE n,k,j =",n,k,j,
          "exact magnitude interval [2^e,2^(e+1)), e =",(-x).bit_length()-1,
          "residue mod 1000000007 =",x%1000000007,flush=True)
    raise SystemExit

hist, off_edge = {}, []
for n in ns:
    mid = n//2
    row = P[n]
    prev = None
    for j in range(J+1):
        nxt = [0]*(len(row)-1)
        best = None
        for k in range(len(row)-2, 0, -1):
            A, B = row[k]**2, row[k-1]*row[k+1]
            nxt[k] = A-B
            if A<B:
                negative(n,k,j+1,nxt[k])
            if k>mid or not B:
                continue
            # A millionth bracket filters exact cross-products. Scanning
            # from the right avoids huge quotients near k=1.
            X = 10**6*A
            if best is not None and X >= (best+1)*B:
                continue
            q = X//B
            if best is None or q<best or A*bestB<bestA*B:
                best, bestk, bestA, bestB = q,k,A,B
        if bestk != mid:
            off_edge.append((n,j,bestk))
        passes = (best >= 2618034 or
                  (best == 2618033 and (2*bestA-3*bestB)**2 >= 5*bestB**2))
        if passes:
            print(n,j,prev,(bestk,best),flush=True)
            hist[j] = hist.get(j,0)+1
            break
        prev = (bestk,best)
        row = nxt
    else:
        print("MISS through",J,"n",n,prev,flush=True)

print("sites",sum(n//2 for n in ns),"stopping depth histogram",hist,
      "minimizers away from floor(n/2)",off_edge,
      "seconds",round(monotonic()-start,1),flush=True)
```
