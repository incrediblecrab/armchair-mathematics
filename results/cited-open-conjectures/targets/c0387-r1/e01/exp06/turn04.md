```python
from math import comb, sumprod
from fractions import Fraction
from time import monotonic

def stress(p, q):
    s = p + q
    m = s // 2
    K = m + 1
    X = [comb(a+p-1, p-1) for a in range(p*K+1)]
    shift = [tuple((-1)**(r-h)*comb(r,h) for r in range(h,q+1))
             for h in range(q+1)]
    cache = {}

    def weights(A):
        if A not in cache:
            if A <= q:
                cache[A] = X[A::-1]
            else:
                # For f(l) of degree <=q, expand in binom(l,r).
                # Vandermonde sums the r-th basis term to binom(A+p,p+r).
                # Convert the forward differences back to evaluations f(0)..f(q).
                v = [comb(A+p,p)]
                for r in range(q):
                    v.append(v[-1]*(A-r)//(p+r+1))
                cache[A] = [sumprod(v[h:],shift[h]) for h in range(q+1)]
        return cache[A]

    layers = [[(weights(k+(p-1)*j), k+(q-1)*j, j) for j in range(k+1)]
              for k in range(K+1)]
    Y = [1]
    for n in range(1,q*K+(q-1)*q+1):
        Y.append(Y[-1]*(n+q)//n)

    # Independent check of the compressed sum at a large height and coupling.
    j = K
    A, B, c = p*K, K, q-1
    direct = sum(x*comb(B+c*l+q,q) for l,x in enumerate(X[A::-1]))
    w = weights(A)
    assert direct == sumprod(w,Y[B:B+c*len(w):c])

    W = [(-1)**a*comb(s+2,a) for a in range(K+1)]
    T = [[comb(s-2*a,i-a) for a in range(i)] for i in range(m+1)]
    prev = None
    decreases = ties = 0
    smallest_step = None
    least = None
    for c in range(1,q):
        L = [sum(sumprod(w,Y[b-c*j:b-c*j+c*len(w):c])
                 for w,b,j in layer) for layer in layers]
        h = [sumprod(W[:i+1],L[i::-1]) for i in range(K+1)]
        g = []
        for i in range(m+1):
            g.append(h[i]-sumprod(g,T[i]))
        assert h[K] == h[s-K]
        for i,v in enumerate(g[1:],1):
            if least is None or v < least[0]:
                least = (v,p,q,c,i)
            if v <= 0:
                print("NONPOSITIVE",p,q,c,i,"L",L,"h through",K,h,"gamma",g,flush=True)
                if v < 0:
                    raise SystemExit
            if prev is not None:
                a = prev[i]
                decreases += v < a
                ties += v == a
                if smallest_step is None or v*smallest_step[1] < a*smallest_step[0]:
                    smallest_step = (v,a,p,q,c-1,i)
        prev = g
    return least,smallest_step,decreases,ties

start = monotonic()
pairs = []
triples = entries = comps = decreases = ties = 0
minimum = step = None
for s in (64,96,128,160,192,224,256):
    for p in (s-2,2,s//2,s//4,3*s//4,3,s-3):
        q = s-p
        least,st,dec,eq = stress(p,q)
        pairs.append((p,q))
        triples += q-1
        entries += (q-1)*(s//2)
        comps += (q-2)*(s//2)
        decreases += dec
        ties += eq
        minimum = min(minimum,least) if minimum else least
        if st and (step is None or st[0]*step[1] < step[0]*st[1]):
            step = st
        print("completed",p,q,"cumulative triples, gamma entries, comparisons, decreases, ties:",
              triples,entries,comps,decreases,ties,flush=True)
        if monotonic()-start > 185:
            break
    if monotonic()-start > 185:
        break
print("minimum gamma (value,p,q,c,i):",minimum)
if step:
    v,a,p,q,c,i = step
    print("minimum adjacent ratio gamma(c+1)/gamma(c):",Fraction(v,a),"at",p,q,c,i)
```
