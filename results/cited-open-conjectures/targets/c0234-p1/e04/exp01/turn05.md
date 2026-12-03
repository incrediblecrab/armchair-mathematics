```python
from itertools import product, combinations
from collections import defaultdict
import sympy as sp

class Field:
    def __init__(self, p, d):
        q = p**d
        self.p, self.q = p, q
        h = p**(d//2)

        def digit_add(x, y):
            v, place = 0, 1
            while x or y:
                v += ((x+y) % p)*place
                place *= p
                x //= p
                y //= p
            return v

        if p == 2:
            self.add = lambda x, y: x ^ y
        else:
            tab = [[digit_add(x, y) for y in range(q//h)] for x in range(q//h)]
            self.add = lambda x, y: tab[x%h][y%h] + h*tab[x//h][y//h]
        self.neg = [sum((-((x//p**j) % p) % p)*p**j for j in range(d))
                    for x in range(q)]
        for mod in range(1, q):
            if mod % p == 0:
                continue
            red = [sum((-c*((mod//p**j) % p) % p)*p**j for j in range(d))
                   for c in range(p)]
            powers = []
            x = 1
            while True:
                powers.append(x)
                x = self.add(x*p % q, red[x//(q//p)])
                if x == 1:
                    break
            if len(powers) == q-1:
                break
        assert len(powers) == q-1
        self.mod = mod
        log = [0]*q
        for i, x in enumerate(powers):
            log[x] = i
        self.mul = lambda x, y: powers[(log[x]+log[y]) % (q-1)] if x and y else 0
        self.inv = [None] + [powers[-log[x] % (q-1)] for x in range(1, q)]

def alphabet(p):
    forms = [(0,x,0,1) for x in range(1,p-1)]
    for v in product(range(p), repeat=4):
        a,b,c,d = v
        if (a*d-b*c) % p and next(x for x in v if x) == 1:
            forms.append(v)
    return sorted(forms, key=lambda v: (sum(x != 0 for x in v), v))

def evaluate(F, form):
    a,b,c,d = form
    x = F.p  # residue of the polynomial indeterminate
    return F.mul(F.add(F.mul(a,x),b), F.inv[F.add(F.mul(c,x),d)])

def matchings(m):
    return [[u for u in combinations(range(m),j)
             if all((i+1) % m not in u for i in u)] for j in range(1,m//2+1)]

def search(p, m):
    # After clearing the common denominator, every matching sum has degree
    # at most m: a matching uses each b_i numerator/denominator at most once.
    # Evaluation at an element of degree m+1 is therefore an exact zero test.
    F = Field(p, m+1)
    A,M,N = F.add,F.mul,F.neg
    forms = alphabet(p)
    vals = [evaluate(F,v) for v in forms]
    edge = [[N[M(b,A(1,c))] for c in vals] for b in vals]
    start = forms.index((1,0,0,1))
    idx = range(len(forms))
    groups = matchings(m)
    split = m//2
    hits = 0

    def path(seq):
        acc = 0
        for i,j in zip(seq,seq[1:]):
            acc = A(acc,edge[i][j])
        return acc

    for mid in idx:
        part = defaultdict(list)
        for word in product(idx,repeat=split-1):
            seq = (start,)+word+(mid,)
            part[path(seq)].append(seq)
        for word in product(idx,repeat=m-split-1):
            for left in part.get(N[path((mid,)+word+(start,))], ()):
                seq = left+word
                z = [edge[seq[i]][seq[(i+1)%m]] for i in range(m)]
                hits += 1
                for group in groups[1:]:
                    v = 0
                    for u in group:
                        term = 1
                        for i in u:
                            term = M(term,z[i])
                        v = A(v,term)
                    if v:
                        break
                else:
                    return [forms[i] for i in seq], hits
    return None, hits

def symbolic_certificate(p, bs):
    t = sp.Symbol("t")
    P = lambda v: sp.Poly(v,t,modulus=p)
    u = [P(a*t+b) for a,b,c,d in bs]
    v = [P(c*t+d) for a,b,c,d in bs]
    nums = []
    for group in matchings(len(bs)):
        total = P(0)
        for tup in group:
            term = P(1)
            for i in range(len(bs)):
                if i in tup:
                    term *= -u[i]
                elif (i-1) % len(bs) in tup:
                    term *= u[i]+v[i]
                else:
                    term *= v[i]
            total += term
        nums.append(total.as_expr())
    assert not any(nums)
    return [str(x.as_expr()/y.as_expr()) for x,y in zip(u,v)], nums

def replay(F, forms):
    A,M,N,I = F.add,F.mul,F.neg,F.inv
    bs = [evaluate(F,v) for v in forms]
    assert all(b not in (0,N[1]) for b in bs)
    zz = [x for b in bs for x in (N[A(1,b)],b,1)]
    n = len(zz)
    w = [1]
    for x in zz[:-1]:
        w.append(I[M(x,w[-1])])
    h = M(w[-1],zz[-1])
    if n%2:
        tail = [M(x,h if j%2 else I[h]) for j,x in enumerate(w)]
    else:
        assert h == N[1]
        tail = [N[x] for x in w]
    stats = []
    for k in (2*n-5,2*n-4):
        L,R = [0]*(k+1),[0]*(k+1)
        vs = []
        for j,x in enumerate(w+tail):
            assert x
            side = j%2
            v,other = (R,L) if side else (L,R)
            vs.append((side,tuple(v)))
            v[0] = A(v[0],x)
            for i in range(2,k+1):
                rhs = M(R[0],L[i-2]) if i%4 >= 2 else M(L[0],R[i-2])
                v[i] = A(rhs,N[other[i]])
                if i == 2 and not side:
                    L[1] = L[2]
        for j,(side,v) in enumerate(vs):
            u = vs[(j+1) % len(vs)][1]
            l,r = (u,v) if side else (v,u)
            assert l[1] == l[2] and r[1] == 0
            assert all(A(l[i],r[i]) == (M(r[0],l[i-2]) if i%4 >= 2 else M(l[0],r[i-2]))
                       for i in range(2,k+1))
        assert not any(L+R) and len(set(vs)) == 2*n
        stats.append((k,len(set(vs))))
    return (F.q,F.mod,bs,stats)

for p,m in [(p,m) for p in (2,3) for m in (4,5,7)] + [(5,4),(7,4)]:
    bs,hits = search(p,m)
    print("p,m",p,m,"M1-zero candidates visited",hits,flush=True)
    if bs is None:
        print("No nonconstant family in this degree-one alphabet; not a graph obstruction.",
              flush=True)
    else:
        print("b(t), cleared matching numerators:",symbolic_certificate(p,bs),
              "equation (1) replays (q,modulus low digits,b,k/distinct):",
              [replay(Field(p,d),bs) for d in (2,3)],flush=True)
```
