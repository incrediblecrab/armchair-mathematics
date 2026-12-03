```python
from collections import Counter
from itertools import combinations
from math import comb

# Store (s,j) for q^(N-s)t^j, stripping the positive factor [n-3]!.
def numerator(R):
    X = [(r,c) for r in range(R) for c in range(R-r)]  # French, zero-based
    n = len(X)
    D = Counter((0,j) for j in range(n))
    def single(x):
        r,c = x
        return (c, R-r-c) if r else (R-1-c, 0)
    W = {x:single(x) for x in X}
    assert Counter(W.values()) == Counter((c,r) for r,c in X)
    D.subtract(W.values())
    for x,y in combinations(X,2):
        r,c = x
        v,b = y
        s,j = (a+h for a,h in zip(W[x],W[y]))
        D[s,j] += 1
        # Binary HHL inv counts [a>c]+[c>b]-[a>b] per triple.
        # These are precisely the changes from the sum of singleton weights.
        ds,dj = 0,0
        if r == v:
            ds = -1
        elif v == r+1:
            if c < b:
                ds = -1
            elif c == b:
                ds,dj = R-v-b-1, -(R-v-b)
        D[s+ds,j+dj+1] -= 1
    return {p:a for p,a in D.items() if a}

# Independent literal evaluation of all binary inversion triples for the first shape.
def literal(R):
    X = [(r,c) for r in range(R) for c in range(R-r)]
    D = Counter((0,j) for j in range(len(X)))
    D.subtract((c,r) for r,c in X)
    for (r,c),(v,b) in combinations(X,2):
        D[c+b,r+v] += 1
        f = {x:1+int(x in ((r,c),(v,b))) for x in X}
        inv = maj = 0
        for i,j in X:
            a = f[i,j]
            south = f.get((i-1,j),3)
            maj += (R-i-j)*(a>south)
            for k in range(j+1,R-i):
                z = f[i,k]
                inv += (int(a>south)+int(z<=south)+int(a<=z) == 1)
        D[inv,maj+1] -= 1
    return {p:a for p,a in D.items() if a}

assert numerator(4) == literal(4)
print("R=4 reduced numerator (s, ascending nonzero (t-degree, coefficient)):")
D = numerator(4)
for s in sorted({s for s,j in D}, reverse=True):
    print(s, sorted((j,a) for (h,j),a in D.items() if h==s))

for R in range(4,26):
    n,N,U = comb(R+1,2),comb(R+1,3),2*R-3
    D = numerator(R)
    b = max(j for s,j in D)
    K = b+1
    assert min(s for s,j in D)==0 and max(s for s,j in D)==U
    # Compare every integer-knot slope to the boundary-pair formula.
    weights = Counter()
    for (s,j),a in D.items():
        weights[s] += a
    for z in range(U+1):
        left = sum(a*max(0,s-z) for s,a in weights.items())
        right = sum(max(0,min(z,u,u+1,2*u+1-z))
                    for l in range(3,R+1) for u in range(1,l-1))
        assert left==right
    count = gaps = 0
    worst = None
    for k in range(1,K+1):
        p = [0]*(k*U+b+3)
        for (s,j),a in D.items():
            p[k*(U-s)+j] += a
        delta = val = 0
        for d,a in enumerate(p):
            delta += a
            val += delta
            p[d] = val
        assert delta==val==0
        while p and not p[-1]:
            p.pop()
        count += len(p)
        gaps += p.count(0)
        m = min(p)
        if worst is None or m<worst[0]:
            worst = (m,k,p.index(m))
    edge = sorted((j,a) for (s,j),a in D.items() if s==U)
    print("R,n,K,edge,scanned,gaps,min@(k,offset):",
          R,n,K,edge,count,gaps,worst)
```
