```python
from itertools import product, combinations_with_replacement
from math import comb, prod

types = sorted((b for b in product(range(3), repeat=4) if sum(b) <= 6), key=sum)
pred = [[(j, tuple(i for i in range(4) if a[i] == 0 and b[i] == 1))
         for j, a in enumerate(types[:k]) if all(x <= y for x, y in zip(a, b))]
        for k, b in enumerate(types)]

def gamma(n):
    dp = [{0: 1}]
    f = [1] + [0]*63
    for b, edges in zip(types[1:], pred[1:]):
        bit = 1 << (sum(b)-1)
        counts = {}
        for j, enter in edges:
            w = prod(n[i] for i in enter)
            for mask, v in dp[j].items():
                m = mask | bit
                counts[m] = counts.get(m, 0) + w*v
        dp.append(counts)
        for mask, v in counts.items():
            f[mask] += v
    for i in range(6):
        bit = 1 << i
        for m in range(64):
            if m & bit:
                f[m] -= f[m ^ bit]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += f[63 ^ s]
    return tuple(g)

V = [gamma((4,)*k + (3,)*(4-k)) for k in range(5)]
C = [tuple(sum((-1)**(k-i)*comb(k,i)*V[i][j] for i in range(k+1))
           for j in range(4)) for k in range(5)]
print("gamma samples:", V)
print("rows multiplying e_k(n-3):", C)

def evaluate(n):
    e = [1,0,0,0,0]
    for v in n:
        for i in range(4,0,-1):
            e[i] += (v-3)*e[i-1]
    return tuple(sum(e[k]*C[k][j] for k in range(5)) for j in range(4))

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

n = (3,5,11,101)
assert gamma(n) == evaluate(n)
print("unequal check:", n, evaluate(n), disc(evaluate(n)))

# Encode monomials by base-5 exponent vectors: no exponent in D exceeds four.
E = [sum(5**i for i in range(4) if m >> i & 1) for m in range(16)]
a,b,c,d = [{E[m]: C[m.bit_count()][j] for m in range(16)} for j in range(4)]

def mul(p,q):
    r = {}
    for i,v in p.items():
        for j,w in q.items():
            r[i+j] = r.get(i+j,0) + v*w
    return r

D = {}
for k,p,q,r,s in [(1,b,b,c,c),(-4,a,c,c,c),(-4,b,b,b,d),
                  (-27,a,a,d,d),(18,a,b,c,d)]:
    for m,v in mul(mul(p,q),mul(r,s)).items():
        D[m] = D.get(m,0) + k*v

assert D[0] == disc(V[0])
assert sum(v*prod((n[i]-3)**((m//5**i)%5) for i in range(4))
           for m,v in D.items()) == disc(evaluate(n))
print("D: positive/zero/negative coefficient counts, minimum, constant:",
      tuple(sum((v>0)-(v<0)==s for v in D.values()) for s in (1,0,-1)),
      min(D.values()), D[0])

# A common sign change for all five basis cubics is a shorter family certificate.
for den in (1,2,4,8,16):
    pos = neg = None
    for p in range(1,501*den):
        vals = [((-a*p+b*den)*(-p)+c*den**2)*(-p)+d*den**3 for a,b,c,d in C]
        if neg is None and max(vals)<0:
            neg = (p, vals)
        if neg is not None and min(vals)>0:
            pos = (p, vals)
            break
    if pos:
        print("separators: (numerator of -y, denominator, den^3 times row values):",
              (pos[0],den,pos[1]), (neg[0],den,neg[1]))
        break

if min(D.values()) < 0:
    sizes = [3,4,5,7,10,20,50,100,1000,10**5,10**10,10**30]
    for n in combinations_with_replacement(sizes,4):
        g = evaluate(n)
        if disc(g)<0:
            assert gamma(n)==g
            print("COUNTEREXAMPLE:", n, g, disc(g))
            break
    else:
        print("No negative D on the unequal-size grid:", sizes)
```
