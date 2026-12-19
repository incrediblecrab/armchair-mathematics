```python
from collections import Counter, defaultdict
from itertools import product
from math import factorial
from time import monotonic

def trim(p):
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p

def times(p, exps):
    for e in exps:
        p = [a-b for a,b in zip(p + [0]*e, [0]*e + p)]
    return p

def divide(p, exps):
    p = trim(p[:])
    if p == [0]:
        return p
    for e in exps:
        assert len(p) > e, ("degree in exact division", len(p)-1, e)
        for i in range(e, len(p)):
            p[i] += p[i-e]
        assert not any(p[-e:]), ("nonzero polynomial remainder", e, p[-e:])
        del p[-e:]
    return p

def unpack(v, bits):
    if not v:
        return [0]
    sign = 1 if v > 0 else -1
    v = abs(v)
    w = bits//8
    buf = v.to_bytes(((v.bit_length()+bits-1)//bits)*w, "little")
    base = 1 << bits
    p, carry = [], 0
    for i in range(0, len(buf), w):
        z = int.from_bytes(buf[i:i+w], "little") + carry
        carry = int(z >= base//2)
        p.append(sign*(z-carry*base))
    if carry:
        p.append(sign)
    return trim(p)

def graph(top):
    todo, seen, bysize = [top], {top}, defaultdict(list)
    while todo:
        mu = todo.pop()
        n = sum(mu)
        edges = defaultdict(list)
        if mu:
            col = [sum(a >= i for a in mu) for i in range(1, mu[0]+1)] + [0]
            for v in product(*(range(b,a+1) for a,b in zip(mu, mu[1:]+(0,)))):
                if v == mu:
                    continue
                nu = tuple(a for a in v if a)
                if nu not in seen:
                    todo.append(nu)
                    seen.add(nu)
                delta = [col[i]-sum(a > i for a in nu) for i in range(mu[0])] + [0]
                phi = tuple(col[i]-col[i+1] for i in range(mu[0])
                            if delta[i] and not delta[i+1])
                assert phi and min(phi) > 0
                edges[n-sum(nu)].append((nu,phi))
        bysize[n].append((mu,edges))
    return bysize

def extract(n, k, F):
    # R_jb = (q;q)_n [x^(n-b)y^b] P_(n-j,j)(x,y) / c'_(n-j,j).
    # P_(n-j,j)=(xy)^j P_(n-2j); use the one-row Cauchy formula.
    def factors(j,b):
        l = n-2*j
        u,w = b-j,n-b-j
        R = Counter(k*i for i in range(1,n+1))
        for size in (j,u,w):
            R.subtract(k*i for i in range(1,size+1))
        for size in (u,w):
            R.update(1+k*i for i in range(size))
        R.subtract(1+k*i for i in range(l))
        R.subtract(1+k*i for i in range(l+1,n-j+1))
        return R

    C = []
    for b,f in enumerate(F):
        row = [factors(j,b) for j in range(b+1)]
        den = Counter()
        for r in row:
            den |= -r
        v = times(f, den.elements())
        for j,r in enumerate(row[:-1]):
            z = times(C[j], (r+den).elements())
            if len(z) > len(v):
                v.extend([0]*(len(z)-len(v)))
            for i,a in enumerate(z):
                v[i] -= a
        C.append(divide(v, (row[b]+den).elements()))
    return C

def compute(top, targets, ks, consume):
    G = graph(top)
    N = sum(top)
    # A strip of size h has at most h phi factors and h-1 other
    # binomials. Each chain refines to a saturated chain; encode it by
    # the refinement and a subset of its cuts. There are also <=2^N
    # x/y choices. Thus every packed polynomial has l1 <= N! 16^N.
    bound = factorial(N) * 16**N
    bits = 8*((bound.bit_length()+1+7)//8)
    for k in ks:
        clock = monotonic()
        store = {(): [1]}
        for n in range(1,N+1):
            for mu,groups in G[n]:
                A = [0]*(1+n//2)
                for h,edges in groups.items():
                    j = n-h
                    T = [0]*(1+j//2)
                    for nu,phi in edges:
                        for d,v in enumerate(store[nu]):
                            for e in phi:
                                v -= v << (bits*e)
                            T[d] += v
                    for d,v in enumerate(T):
                        for i in range(j+1,n):
                            v -= v << (bits*k*i)
                        T[d] = v
                    # Strip off x, then y. The intermediate alphabet
                    # y+q(x+y)/(1-q)=(qx+y)/(1-q) gives the first term.
                    # Isolating the two empty strips cancels 1-q^n.
                    for b in range(len(A)):
                        if b <= j:
                            A[b] += T[min(b,j-b)] << (bits*k*(j-b))
                        if b >= h:
                            A[b] += T[min(b-h,n-b)] << (bits*k*j)
                store[mu] = A
                if mu in targets:
                    F = [divide(unpack(v,bits), [1]*n) for v in A]
                    consume(mu,k,extract(n,k,F))
            if n >= top[0]:
                for old,_ in G[n-top[0]]:
                    store.pop(old, None)
        print("finished", N, k, "seconds", round(monotonic()-clock,2), flush=True)

def control(mu,k,C):
    if mu == (2,2):
        # Direct two-variable comparison for (3,1)->(2,2):
        # H_(3,1) * ((1-t)(1+q)/(1-qt) - (1-t)).
        expected = [0]*k + [1] + [2]*(2*k+1) + [1]
        assert C[1] == expected, (C[1],expected)
        print("control", mu, k, C[1], flush=True)
    else:
        n = sum(mu)
        p = [1]
        for i in range(1,n+1):
            p = divide(times(p,[i]),[1])
        for b,c in enumerate(C):
            a = n-b
            shift = k*(a*(a-1)//2+b*(b-1)//2)
            assert c == [0]*shift+p
        print("column control", n, k, len(C), "full polynomials matched", flush=True)

compute((2,2), {(2,2)}, (2,), control)
compute((1,)*8, {(1,)*8}, (2,), control)

targets = {tuple(range(m,1,-1))+(1,)*s for m,s in product((5,6),(4,8))}
grand = [0,0,0,0]
def summarize(mu,k,C):
    n = sum(mu)
    lows, heads, tails = [], [], []
    pos = neg = gaps = 0
    for b,p in enumerate(C):
        a = n-b
        lo = next(i for i,v in enumerate(p) if v)
        D = k*(a*(a-1)//2+b*(b-1)//2)+sum(i*v for i,v in enumerate(mu))
        assert len(p)-1 == D, (mu,k,a,b,len(p)-1,D)
        lows.append(lo)
        heads.append(p[lo])
        tails.append(p[-1])
        pos += sum(v>0 for v in p)
        neg += sum(v<0 for v in p)
        gaps += p[lo:].count(0)
        if any(v<0 for v in p):
            d = next(d for d,v in enumerate(p) if v<0)
            print("NEGATIVE", (a,b),mu,k,d,p[d],flush=True)
    grand[:] = [x+y for x,y in zip(grand,(len(C),pos,neg,gaps))]
    print("m,s,k", mu[0],mu.count(1),k, "polys,pos,neg,gaps",len(C),pos,neg,gaps,
          "low degrees", lows,"initial values", heads, "top values",sorted(set(tails)),flush=True)
    p = C[-1]
    lo = lows[-1]
    mid = (lo+len(p)-1)//2
    print("balanced source", (n-n//2,n//2), "support bounds", (lo,len(p)-1),
          "low3",p[lo:lo+3],"high3",p[-3:],"mid",mid,p[mid],flush=True)

compute(tuple(range(6,1,-1))+(1,)*8, targets, (2,5,9), summarize)
print("TOTAL polys,pos,neg,gaps", grand)
```
