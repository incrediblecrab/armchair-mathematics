```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

# Work outside (1+u+v)^A. Each exponent fits in one hex digit:
# m+n+B+C <= 4 and F <= 5 in the simultaneous-deficit cases.
letters = "wuvste"
def pack(word):
    return sum(1 << (4 * letters.index(c)) for c in word)
def unpack(q):
    return tuple((q >> (4*r)) & 15 for r in range(6))
factors = tuple(tuple(pack(word) for word in words.split()) for words in (
    "w ev es esu",             # 35
    "tw tev sw swe",           # 57
    "ut _ e v ve us use",      # 17
    "t ut v ve s se us use",   # 37
    "_ v us ut",               # 18
) for words in [words.replace("_", "X")]) if False else tuple(
    tuple(pack("" if word == "1" else word) for word in words.split())
    for words in ("w ev es esu", "tw tev sw swe", "ut 1 e v ve us use",
                  "t ut v ve s se us use", "1 v us ut")
)

@lru_cache(maxsize=32)
def expansion(powers):
    p = {0: 1}
    for terms, power in zip(factors, powers):
        for _ in range(power):
            q = defaultdict(int)
            for x, a in p.items():
                for y in terms:
                    q[x+y] += a
            p = q
    return tuple((*unpack(x), a) for x, a in p.items())

def negative_at(c, b, a):
    # Find an integer A >= 0 with c+b*A+a*A^2 < 0, or prove none.
    if c < 0:
        return 0
    if a < 0 or (a == 0 and b < 0):
        x = 1
        while c + x*(b+a*x) >= 0:
            x *= 2
        return x
    if a > 0 and b < 0:
        x = (-b)//(2*a)
        for t in (x, x+1):
            if c + t*(b+a*t) < 0:
                return t
    return None

counts = Counter()
by_deficit = defaultdict(Counter)
example = None
candidate = None
for d3, d5 in product(range(1,5), repeat=2):
    total = 6-d3-d5
    for m in range(total+1):
        for n in range(total-m+1):
            if m+n < 2:
                continue
            for B in range(total-m-n+1):
                C = total-m-n-B
                gamma, delta = m+n+d3, B+C+n+d5
                for d4 in range(1,5):
                    bucket = by_deficit[d3,d4,d5]
                    for F in range(max(n,2)+d3+d5, 6-B-d4+1):
                        h = B+F+d4
                        powers = m,n,B,C,F
                        counts["bounded power/deficit tuples"] += 1
                        bucket["tuples"] += 1
                        rows = defaultdict(lambda: defaultdict(lambda: [0,0]))
                        for i,j,k,g,d,eps,coef in expansion(powers):
                            if (g,d) != (gamma,delta) or j < h:
                                continue
                            z = j-h
                            assert z in (0,1)
                            # binom(A,z)*binom(z,beta-k), z=0 or 1
                            for beta in range(k,k+z+1):
                                rows[beta,eps][i][z] += coef
                        for (beta,eps), row in rows.items():
                            for I in sorted(row):
                                if I-2 not in row:
                                    continue
                                assert F >= max(n,I)+d3+d5
                                L, M, R = row[I-2], row.get(I-1,(0,0)), row[I]
                                c = M[0]**2-L[0]*R[0]
                                b = 2*M[0]*M[1]-L[0]*R[1]-L[1]*R[0]
                                a = M[1]**2-L[1]*R[1]
                                counts["positive-endpoint symbolic triples"] += 1
                                bucket["triples"] += 1
                                counts["degree "+str(2 if a else 1 if b else 0)] += 1
                                counts["negative monomial coefficients"] += sum(t<0 for t in (c,b,a))
                                bad = negative_at(c,b,a)
                                if bad is not None:
                                    candidate = (powers,(d3,d4,d5),bad,I-1,
                                                 (bad+h,beta,gamma,delta,eps),L,M,R)
                                    break
                                if example is None or (not example[0] and a):
                                    example = (a,powers,(d3,d4,d5),I-1,
                                               (h,beta,gamma,delta,eps),L,M,R,(c,b,a))
                        if candidate:
                            break

print("K=6 triple deficits:", dict(counts))
print("profile: (admissible tuples, symbolic triples)")
print({k:(v["tuples"],v["triples"]) for k,v in sorted(by_deficit.items()) if v["tuples"]})
print("example (quadratic lead,powers,d345,center i,(alpha-A,beta,gamma,delta,eps),"
      " L/M/R as (constant,A coefficient), determinant ascending):", example)
print("negative requiring independent Ptolemy extraction:", candidate)
```
