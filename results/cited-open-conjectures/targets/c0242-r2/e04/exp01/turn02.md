```python
from math import comb, isqrt
from time import monotonic
from itertools import product
from collections import Counter, defaultdict

def kernel(n, parity):
    h = (n+1)//2
    r = [n-2*k for k in range(h)]
    w = [(-1)**k * comb(n,k) * r[k]**parity for k in range(h)]
    v = [x*t*t for x,t in zip(w,r)]
    B = []
    for k in range(2,h):
        x1, e = divmod(-w[k]*(r[k]**2-r[0]**2), w[1]*(r[1]**2-r[0]**2))
        assert not e
        x0, e = divmod(-w[k]-w[1]*x1, w[0])
        assert not e
        b = [x0,x1] + [int(i==k) for i in range(2,h)]
        assert sum(x*y for x,y in zip(b,w)) == sum(x*y for x,y in zip(b,v)) == 0
        B.append(b)
    # Rows 0 and 1 of the equation matrix have independent columns 0 and 1.
    # Every integer choice of coordinates 2,...,h-1 is realized, uniquely.
    return w,v,B

def gram_data(B):
    d = len(B)
    L = [[sum(x*y for x,y in zip(b,c)) for c in B[:i+1]] for i,b in enumerate(B)]
    D = [1]
    for j in range(d):
        old, p = D[-1], L[j][j]
        assert p > 0
        for i in range(j+1,d):
            row = L[i]
            a = row[j]
            for t in range(j+1,i+1):
                row[t] = (p*row[t]-a*L[t][j])//old
        D.append(p)
    return D,L

def reduced(B):
    # Fraction-free LLL. D[j] is the leading j-row Gram determinant;
    # L[i][j] = D[j+1]*mu[i,j] for i>j.
    D,L = gram_data(B)
    det = D[-1]
    def size(i,j):
        p = D[j+1]
        m = (2*L[i][j]+p)//(2*p)
        if m:
            B[i] = [x-m*y for x,y in zip(B[i],B[j])]
            for t in range(j):
                L[i][t] -= m*L[j][t]
            L[i][j] -= m*p
    k = 1
    swaps = 0
    while k < len(B):
        size(k,k-1)
        A,P,C = D[k-1:k+2]
        s = L[k][k-1]
        u = A*C+s*s
        if 100*u < 99*P*P:
            D[k],e = divmod(u,P)
            assert not e
            for i in range(k+1,len(B)):
                x,y = L[i][k-1:k+1]
                L[i][k-1] = (A*y+s*x)//P
                L[i][k] = (C*x-s*y)//P
            L[k][:k-1],L[k-1][:k-1] = L[k-1][:k-1],L[k][:k-1]
            B[k],B[k-1] = B[k-1],B[k]
            swaps += 1
            k = max(1,k-1)
        else:
            for j in range(k-2,-1,-1):
                size(k,j)
            k += 1
    D2,L2 = gram_data(B)
    assert D2 == D and D[-1] == det
    assert all(L[i][:i] == L2[i][:i] for i in range(len(B)))
    return D,L,swaps

def search(n,parity,seconds):
    start = monotonic()
    w,v,B = kernel(n,parity)
    h,d = len(w),len(B)
    D,L,swaps = reduced(B)
    side = "a" if parity else "b"
    print("basis",n,side,"rank",d,"swaps",swaps,"seconds",round(monotonic()-start,2),flush=True)
    z = [0]*d
    terms = []
    hist = Counter()
    T = defaultdict(list)
    nodes = 0
    deadline = monotonic()+seconds

    def visit(i,U):
        # U/D[i+1] is the remaining squared radius after the fixed suffix.
        nonlocal nodes
        nodes += 1
        if not (nodes & 8191) and monotonic() > deadline:
            raise TimeoutError
        if i < 0:
            x = tuple(sum(t*B[j][k] for j,t in terms) for k in range(h))
            norm = sum(t*t for t in x)
            assert norm == h-U
            hist[norm] += 1
            if max(map(abs,x)) <= 1:
                assert sum(t*a for t,a in zip(x,w)) == sum(t*a for t,a in zip(x,v)) == 0
                T[sum(1<<k for k,t in enumerate(x) if t)].append(x)
            return
        s = sum(t*L[j][i] for j,t in terms)
        P = D[i+1]
        V = U*D[i]
        R = isqrt(V)
        for t in range(-((R+s)//P),(R-s)//P+1):
            y = s+t*P
            newU, e = divmod(V-y*y,P)
            assert not e and newU >= 0
            if t:
                terms.append((i,t))
            visit(i-1,newU)
            if t:
                terms.pop()
    try:
        visit(d-1,h*D[d])
    except TimeoutError:
        print("INCOMPLETE",n,side,"nodes",nodes,"ball_so_far",sum(hist.values()),flush=True)
        return None
    if n==15:
        direct = {x for x in product((-1,0,1), repeat=h)
                  if sum(t*a for t,a in zip(x,w)) == sum(t*a for t,a in zip(x,v)) == 0}
        assert direct == {x for xs in T.values() for x in xs}
    print("complete",n,side,"nodes",nodes,"ball",sum(hist.values()),"ball_by_norm",sorted(hist.items()),
          "ternary",sum(map(len,T.values())),"masks",len(T),
          "ternary_by_weight",sorted(Counter(m.bit_count() for m,xs in T.items() for _ in xs).items()),
          flush=True)
    return T

def match(n,A,B):
    h = (n+1)//2
    full = (1<<h)-1
    count = nonconst = 0
    for m,aa in A.items():
        for a in aa:
            for b in B.get(full^m,()):
                g = [x+y for x,y in zip(a,b)] + [a[i]-b[i] for i in reversed(range(h))]
                assert all(t in (-1,1) for t in g)
                count += 1
                if min(g)==max(g):
                    continue
                nonconst += 1
                S = [k for k,t in enumerate(g) if t==1]
                moments = [sum((-1)**k*comb(n,k)*k**j for k in S) for j in range(4)]
                f = [int(t==1) for t in g]
                degree = -1
                for j in range(n+1):
                    if f[0]:
                        degree,top = j,f[0]
                    f = [y-x for x,y in zip(f,f[1:])]
                assert moments==[0]*4 and degree <= n-4
                print("CANDIDATE",n,"support",S,"moments",moments,"degree",degree,"top_difference",top,flush=True)
    assert count-nonconst==2
    print("MATCH COMPLETE",n,"pairs",count,"nonconstant",nonconst,flush=True)

for n in (15,119,125,143):
    a = search(n,1,39)
    b = search(n,0,39)
    if a is not None and b is not None:
        match(n,a,b)
```
