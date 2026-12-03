```python
from collections import Counter
from functools import cache
from math import comb, gcd

def choose(a, b):
    return comb(a, b) if 0 <= b <= a else 0

def test(n, r, s):
    k = r + s
    bits = (2*k).bit_length()
    mask = (1 << bits) - 1
    x = [1 << (bits*i) for i in range(n)]
    z = [a+b for a, b in zip([0]+x[:-1], x[1:]+[0])]
    D = [r] + [k]*(n-2) + [s]
    P = Counter()

    @cache
    def transitions(i, prev):
        out = []
        for h in range(min(D[i], k-prev)+1):
            mat = [[choose(r-v, u)*choose(s-prev+v, h-u)
                    if (i != 0 or u == h) and (i != n-1 or u == 0) else 0
                    for v in range(r+1)] for u in range(r+1)]
            out.append((h, h*z[i], mat))
        return out

    def visit(i, prev, code, dp):
        if i == n:
            P[code] += sum(dp)
            return
        for h, delta, mat in transitions(i, prev):
            nxt = tuple(sum(a*b for a,b in zip(row,dp)) for row in mat)
            if any(nxt):
                visit(i+1, h, code+delta, nxt)

    visit(0, 0, 0, (1,)+(0,)*r)
    f, g = 0, 1
    for _ in range(n+1):
        f, g = g, f+g
    assert sum(P.values()) == f**k

    if (n,r,s) == (7,1,1):
        # Independent check directly from polygon Ptolemy, with tuple exponents.
        m = (n-1)//2
        N = n+3
        U = list(range(1,m+2))
        V = [N-1-i for i in range(m+1)]
        T = []
        for i in range(m+1):
            T.append((U[i],V[i]))
            if i<m:
                T.append((U[i+1],V[i]))
        zero = (0,)*n
        def mul(A,B):
            ans = Counter()
            for a,ca in A.items():
                for b,cb in B.items():
                    ans[tuple(i+j for i,j in zip(a,b))] += ca*cb
            return ans
        def chord(a,b):
            return arc(*sorted((a,b)))
        @cache
        def arc(a,b):
            if b-a in (1,N-1):
                return Counter({zero:1})
            if (a,b) in T:
                i = T.index((a,b))
                return Counter({tuple(int(j==i) for j in range(n)):1})
            i,u,v = next((i,u,v) for i,(u,v) in enumerate(T)
                         if (a<u<b<v or u<a<v<b))
            A = mul(chord(a,u),chord(b,v)) + mul(chord(a,v),chord(b,u))
            return Counter({tuple(t-int(i==j) for j,t in enumerate(e)):c
                            for e,c in A.items()})
        actual = mul(chord(0,V[m]),chord(U[0],m+2))
        assert {sum((a+d)*w for a,d,w in zip(e,D,x)):c for e,c in actual.items()} == P

    def witness(code,j):
        beta = [(code//w)&mask for w in x]
        base = code-beta[j]*x[j]
        fixed = [a-d for a,d in zip(beta,D)]
        fixed[j] = 'q'
        return (n,r,s,j+1,fixed,
                [(a-D[j], P[base+a*x[j]]) for a in range(2*k+1)
                 if P[base+a*x[j]]])
    # Odd-coordinate slices are singletons or zero: the alternating sum
    # of odd numerator exponents vanishes since each even height cancels.
    slices = triples = 0
    best = None
    for j in range(1,n,2):
        w = x[j]
        for code,c in P.items():
            a = (code//w)&mask
            left = P[code-w] if a else 0
            if not left:
                slices += 1
                if any(code-i*w in P for i in range(2,a+1)):
                    print("INTERNAL ZERO:",witness(code,j),flush=True)
                    return False
            right = P[code+w] if a<2*k else 0
            if left and right:
                triples += 1
                num, den = c*c, left*right
                if num < den:
                    print("STRICT LC DEFECT:",(left,c,right),witness(code,j),flush=True)
                    return False
                if best is None or num*best[1]<den*best[0]:
                    g = gcd(num,den)
                    best = (num//g,den//g,code,j,left,c,right)
    print((n,r,s),"terms",len(P),"even slices",slices,"positive triples",triples,
          "minimum C^2/(LR) and triple",None if best is None else (best[:2],best[4:]),
          flush=True)
    if n==7 and s==3 and best:
        print("example",witness(best[2],best[3]),flush=True)
    return True

for n,r,s in [(7,1,s) for s in (1,2,3,4,6,8)] + [
    (9,1,1),(9,1,2),(9,1,3),(11,1,1),(11,1,2),(13,1,1),(15,1,1),
    (7,2,2),(7,2,4),(9,2,2)]:
    if not test(n,r,s):
        break
```
