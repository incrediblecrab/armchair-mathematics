```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb

F = tuple(product(range(3), repeat=2))
Z = F[1:]
W = [tuple((a*x+b*y) % 3 for x,y in Z) for a,b in F]
dot = [[(a*x+b*y) % 3 for x,y in F] for a,b in F]
extras = list(combinations_with_replacement(range(3), 5))

def extra_poly(b):
    Q = Counter({(0,0): 1})
    for t in b:
        Q += Counter({(i+1,(a+t)%3): v for (i,a),v in Q.items()})
    return Q

Qs = [extra_poly(b) for b in extras]
tests = [tuple(sum(1 << (15-i) for i,a in Q if (a+h)%3 == 0)
               for h in range(3)) for Q in Qs]

# First exhaust all templates constant in sign AND tag at each coordinate,
# with arbitrary multiplicities totaling 24. Four available triples of
# identical elements give (12,0) directly. Otherwise c_i=3q_i+r_i,
# sum q_i=3, and all r_i=2 except one 1. GL(2,3) moves that index to 0;
# global sign reversal allows sign[0]=+1.
stats = Counter()
first = {}
for loc in combinations_with_replacement(range(8), 3):
    c = [2-(i==0)+3*loc.count(i) for i in range(8)]
    for tail in product((1,-1), repeat=7):
        s = (1,)+tail
        masks = []
        for w in W:
            lo = hi = 0
            for n,sign,x in zip(c,s,w):
                r = (sign*x) % 3
                if r > n:
                    break
                lo += r
                hi += n-(n-r)%3
            else:
                masks.append(sum(1<<j for j in range(lo,hi+1,3)))
                continue
            masks.append(0)
        has12 = any(M & (1<<12) for M in masks)
        for L in range(9):
            P = [0]*3
            for M,h in zip(masks,dot[L]):
                P[h] |= M
            stats["normalized templates x tag functionals"] += 1
            if P[0] & (1<<12):
                stats["(12,0) directly"] += 1
                continue
            key = "projected 12" if has12 else "no projected 12"
            stats[key] += 1
            first.setdefault(key, (c,s,F[L],P))
            for b,T in zip(extras,tests):
                if not any(M & t for M,t in zip(P,T)):
                    stats["m=1 failures"] += 1
                    first.setdefault("failure", (c,s,F[L],P,b))
print(stats)
print("first exceptional cases (length supports encoded as bitsets):",first)

# Indexed nine-word polynomial, not just support, for a reproducible case.
def indexed(c,s,L):
    # Z starts (0,1),(0,2),(1,0); realize L=(a,b) using locations 0,2.
    tags = [0]*8
    tags[0],tags[2] = s[0]*L[1]%3,s[2]*L[0]%3
    P = Counter()
    for u,w in zip(F,W):
        A = {0:1}
        for n,sign,x in zip(c,s,w):
            B = Counter()
            for j in range(sign*x%3,n+1,3):
                for i,v in A.items():
                    B[i+j] += v*comb(n,j)
            A = B
        h = sum(a*b for a,b in zip(u,L))%3
        P.update({(i,h):v for i,v in A.items()})
    return tags,P
example = first.get("failure") or first.get("no projected 12") or first.get("projected 12")
if example:
    c,s,L,_ = example[:4]
    tags,P = indexed(c,s,L)
    counts = [sum(v*P[15-i,(-a)%3] for (i,a),v in Q.items()) for Q in Qs]
    print("example c, signs, tags:",c,s,tags)
    print("indexed P by tag (length:coefficient):",
          [{i:v for (i,a),v in sorted(P.items()) if a==h} for h in range(3)])
    print("minimum N15 across extras, attaining extras:", min(counts),extras[counts.index(min(counts))])
```

