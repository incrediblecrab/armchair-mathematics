```python
from collections import defaultdict, Counter
from math import comb, gcd, prod
from functools import reduce
from itertools import accumulate
import sympy as sp

s, q = sp.symbols("s q")

def first(r):
    m, e = divmod(r, 2)
    H = [r * comb(m+j+e, 2*j+e) // (m+j+e) for j in range(m+1)]
    f = {}
    for i in range(m+1):
        for j in range(m-i+1):
            k = m-i-j
            c, rem = divmod(comb(m+i, 2*i+1-e)*H[j]*H[k], r)
            assert rem == 0
            if c:
                f[2*i+1-e, 2*j+e, 2*k+e] = c
    return f

def singleton(f):
    g = defaultdict(int)
    for n, c in f.items():
        for h in range(3):
            if n[h]:
                v = tuple(x+1-2*(l == h) for l,x in enumerate(n))
                g[v] += c*n[h]
    return g

def doubleton(f):
    # [u²]f(U,V,W) = (D²f + sum_i x_i(sum_{j!=i} x_j²) d_i f)/2.
    g = singleton(singleton(f))
    for n,c in f.items():
        for j in range(3):
            if sum(n) != n[j]:
                v = tuple(x+2*(l == j) for l,x in enumerate(n))
                g[v] += (sum(n)-n[j])*c
    assert all(c % 2 == 0 for c in g.values())
    return {v:c//2 for v,c in g.items()}

def reduced(f, word):
    N = sum(word)
    assert sum(f.values())*(N+1) == prod(comb(n+p,p) for n,p in zip(accumulate(word),word))
    e = N % 2
    assert all(sum(v)==N+1 and tuple(x%2 for x in v)==(1-e,e,e) for v in f)
    P = {tuple(x//2 for x in v):c for v,c in f.items()}
    assert all(P.get((i,k,j))==c for (i,j,k),c in P.items())
    return P

def primitive(v):
    v = list(v)  # ascending
    while v and not v[-1]:
        v.pop()
    if not v:
        return v
    g = reduce(gcd,v,0)
    return [x//g for x in v]

def sturm(v):
    A = primitive(v)
    B = primitive([i*A[i] for i in range(1,len(A))])
    chain = [A]
    while B:
        chain.append(B)
        while len(A)>=len(B):
            shift = len(A)-len(B)
            h = A[-1] * (1 if B[-1]>0 else -1)
            A = [x*abs(B[-1]) for x in A]
            for i,y in enumerate(B):
                A[i+shift] -= h*y
            A = primitive(A)
        A,B = B,[-x for x in A]
    def variations(negative):
        signs = [(p[-1]>0) ^ (negative and len(p)%2==0) for p in chain]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return variations(True), variations(False), len(chain[-1])-1

def slices(P,word,stats):
    m = sum(word)//2
    for i in range(m+1):
        S = [P.get((i,j,m-i-j),0) for j in range(m-i+1)]
        if not any(S):
            stats["zero"] += 1
            continue
        v = primitive(S)
        a,b,g = sturm(v)
        if a-b != len(v)-1-g:
            sf = sp.Poly.from_list(v[::-1],s).sqf_part()
            av,bv,_ = sturm([int(c) for c in sf.all_coeffs()[::-1]])
            print("COUNTEREXAMPLE word, index, ascending integer slice, square-free degree, variations:",
                  word,i,S,sf.degree(),(av,bv),flush=True)
            raise SystemExit
        stats["nonzero"] += 1
        stats["distinct roots"] += a-b
        stats["multiplicity excess"] += g
        stats["zeros at origin (slices)"] += int(not S[0])
        if word==(13,2) and i==0:
            print("Example (13,2), i=0: ascending S, Sturm(-inf,+inf), gcd degree:",S,(a,b),g)

def pencil_rows(P):
    m = max(sum(n) for n in P)
    rows = [[0]*(m-l+1) for l in range(m+1)]
    content = reduce(gcd,P.values())
    for (i,j,k),c in P.items():
        c //= content
        for h in range(i+1):
            u = c*comb(i,h)
            for a in range(j+1):
                v = u*comb(j,a)*(-1)**(j-a)
                for b in range(k+1):
                    rows[i-h+a+b][h] += v*comb(k,b)
    return rows

def ev(p,x):
    v = 0
    for c in reversed(p):
        v = v*x+c
    return v

def disc_at(rows,x):
    v = [ev(p,x) for p in reversed(rows)]
    return int(sp.Poly.from_list(v,s,domain=sp.ZZ).discriminant())

def discriminant_even(rows):
    # D(q) is even by Y,Z symmetry. Interpolate D in z=q² over Z;
    # the homogeneous discriminant bound in q is m(m-1).
    m = len(rows)-1
    L = m*(m-1)//2
    nodes = [i*i for i in range(L+1)]
    values = [disc_at(rows,i) for i in range(L+1)]
    newton = []
    for h in range(L+1):
        newton.append(values[0])
        nxt = []
        for j in range(len(values)-1):
            a,r = divmod(values[j+1]-values[j],nodes[j+h+1]-nodes[j])
            assert not r
            nxt.append(a)
        values = nxt
    p = []
    for h in range(L,-1,-1):
        p = [a-b*nodes[h] for a,b in zip([0]+p,p+[0])]
        p[0] += newton[h]
    assert ev(p,(L+1)**2)==disc_at(rows,-L-1)
    return primitive(p)

def shift1(p):
    n = len(p)-1
    return [sum(comb(j,i)*p[j] for j in range(i,n+1)) for i in range(n+1)]

def descartes_clear(p,depth=0):
    # Cover (0,infty) exactly by (0,1), {1}, (1,infty).
    a = [c>0 for c in p if c]
    v = sum(x!=y for x,y in zip(a,a[1:]))
    if not v:
        return 1
    if v==1 or depth==10 or not sum(p):
        return 0
    left = descartes_clear(shift1(p[::-1]),depth+1)
    right = descartes_clear(shift1(p),depth+1) if left else 0
    return left+right if left and right else 0

def test_pencil(P):
    rows = pencil_rows(P)
    m = len(rows)-1
    disc = discriminant_even(rows)
    if not disc:
        return ("generic repeated factor",m),False
    leaves = descartes_clear(disc)
    if leaves:
        samples = [0 if disc[0] else 1]
    else:
        dq = sp.Poly.from_list(
            [disc[j//2] if j%2==0 else 0 for j in range(2*len(disc)-2,-1,-1)],q)
        sf = dq.sqf_part()
        eps = sp.Rational(1,16)
        while True:
            intervals = [I for I,_ in sf.intervals(inf=0,eps=eps) if I!=(0,0)]
            if (not intervals or intervals[0][0]>0) and all(
                    I[1]<J[0] for I,J in zip(intervals,intervals[1:])):
                break
            eps /= 4
        samples = ([intervals[0][0]/2] +
                   [(I[1]+J[0])/2 for I,J in zip(intervals,intervals[1:])] +
                   [intervals[-1][1]+1]) if intervals else [1]
    counts = []
    for x in samples:
        v = sp.Poly.from_list([ev(p,x) for p in rows[::-1]],s,domain=sp.QQ)
        _,z = v.clear_denoms(convert=True)
        a,b,g = sturm([int(c) for c in reversed(z.all_coeffs())])
        assert g==0
        counts.append((a,b))
    return (m,2*(len(disc)-1),leaves,len(samples),tuple(counts),disc[0]==0),all(
        a-b==m for a,b in counts)

# Independent one-block check: U=x+uVW and its cyclic permutations.
U = [{(1,0,0):1}]
for r in range(1,25):
    z = defaultdict(int)
    for h in range(r):
        for (i,j,k),c in U[h].items():
            for (l,m,n),d in U[r-1-h].items():
                z[k+m,i+n,j+l] += c*d
    assert z == first(r)
    U.append(z)

base_stats,tail_stats = Counter(),Counter()
cases = {}
for r in range(13,25):
    f = U[r]
    for a in range(5):
        word = (r,)+(1,)*a+(2,)
        g = doubleton(f)
        P = reduced(g,word)
        slices(P,word,base_stats)
        cases[r,a] = (word,g,P)
        f = singleton(f)
print("All b=0 slices:",dict(base_stats),flush=True)

for r in range(13,25):
    line = []
    for a in range(5):
        word,g,P = cases[r,a]
        cert,ok = test_pencil(P)
        line.append((a,cert,ok))
        if not ok:
            for b in range(1,13):
                g = singleton(g)
                w = word+(1,)*b
                slices(reduced(g,w),w,tail_stats)
    print("r =",r,"(a,(m,deg_q D,Descartes leaves,interval samples,Sturm variations,D(0)=0),stable):",
          line,flush=True)
print("Additional finite-tail slices, if needed:",dict(tail_stats),flush=True)
```
