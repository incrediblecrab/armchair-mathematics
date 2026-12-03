```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from math import prod

m = 4

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def span(cols):
    a = [0]
    for c in cols:
        a += [x ^ c for x in a]
    return a

def pivots(rows):
    p = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in p:
                p[i] = x
                break
            x ^= p[i]
    return p

def join(A,B):
    return A + tuple(b << len(A) for b in B)

def sp(n):
    return 2**(n*n)*prod(4**i-1 for i in range(1,n+1))

@cache
def jordan(s):
    ends = set()
    a = 0
    for k in s:
        a += k
        ends.add(a-1)
    return tuple((1<<i) ^ (0 if i in ends else 2<<i) for i in range(a))

# Coordinates for all invariant alternating forms on the given matrix.
@cache
def forms(C):
    n = len(C)
    e = [(i,j) for i in range(n) for j in range(i+1,n)]
    index = {ij:t for t,ij in enumerate(e)}
    eq = []
    for t,(i,j) in enumerate(e):
        x = 1<<t
        for a in bits(C[i]):
            for b in bits(C[j]):
                if a != b:
                    x ^= 1 << index[min(a,b),max(a,b)]
        eq.append(x)
    p = pivots(eq)
    free = [i for i in range(len(e)) if i not in p]
    basis = []
    for j in free:
        x = 1<<j
        for i in sorted(p):
            if (p[i]&x).bit_count()%2:
                x ^= 1<<i
        basis.append(x)
    def unpack(x):
        rows = [0]*n
        for t in bits(x):
            i,j = e[t]
            rows[i] ^= 1<<j
            rows[j] ^= 1<<i
        return tuple(rows)
    return tuple(e[t] for t in free), tuple(unpack(x) for x in basis)

def form_at(basis,i,n):
    b = [0]*n
    for t in bits(i):
        b = [a^v for a,v in zip(b,basis[t])]
    return tuple(b)

def gl_local(k,r):
    return 2**((k-1)*r*r)*prod(2**r-2**i for i in range(r))

# A maximal unipotent Jordan chain either splits off by itself, or two
# maximal chains with nonzero top cross pairing split off together.
# Enumerate the possible forms on these one- and two-chain modules
# by the action of GL_r(F2[t]/t^k), t=g-I.
@cache
def atoms(k,r):
    s = (k,)*r
    n = k*r
    if n%2:
        return ()
    C = jordan(s)
    free,bs = forms(C)
    gens = []
    for a in range(r):
        for b in range(r):
            for j in range(int(a==b),k):
                M = [1<<i for i in range(n)]
                for h in range(k-j):
                    M[a*k+h] ^= 1<<(b*k+h+j)
                imgs = []
                for F in bs:
                    def entry(i,l):
                        return sum((F[u]&M[l]).bit_count() for u in bits(M[i]))%2
                    imgs.append(sum(entry(i,l)<<v for v,(i,l) in enumerate(free)))
                gens.append(span(imgs))
    seen = set()
    out = []
    for x in range(1<<len(bs)):
        if x in seen:
            continue
        F = form_at(bs,x,n)
        if len(pivots(F)) != n:
            continue
        diag = any(F[i*k] & (1<<(i*k+k-1)) for i in range(r))
        if diag != (r==1):
            continue
        orb = {x}
        todo = [x]
        while todo:
            u = todo.pop()
            for h in gens:
                v = h[u]
                if v not in orb:
                    orb.add(v)
                    todo.append(v)
        seen.update(orb)
        out.append((F,Q(len(orb),gl_local(k,r))))
    return tuple(out)

@cache
def chains(s):
    n = sum(s)
    N = span(tuple(c^(1<<i) for i,c in enumerate(jordan(s))))
    depth = [0]*n
    j = 0
    for k in s:
        depth[j:j+k] = range(k)
        j += k
    height = [n] + [min(depth[i] for i in bits(v)) for v in range(1,1<<n)]
    out = []
    for v in range(1<<n):
        ch = []
        while v:
            ch.append(v)
            v = N[v]
        out.append((tuple(ch),tuple(height[u] for u in ch)))
    return out

@cache
def colors(s,F):
    dual = span(F)
    return tuple((ht,sum(((dual[v]&u).bit_count()%2)<<j for j,u in enumerate(ch)))
                 for v,(ch,ht) in enumerate(chains(s)))

# Exact fusion, not an assumption that auxiliary invariants separate classes.
# A module isometry is determined by the images of the chain generators.
def isometric(s,A,B):
    if A == B:
        return True
    ca,cb = colors(s,A),colors(s,B)
    if Counter(ca) != Counter(cb):
        return False
    ch = chains(s)
    dual = span(B)
    blocks = []
    i = 0
    for k in s:
        opts = [ch[v][0] for v,col in enumerate(cb) if col==ca[1<<i]]
        blocks.append((len(opts),i,k,opts))
        i += k
    blocks.sort()
    def extend(t,prev):
        if t==len(blocks):
            return True
        _,i,k,opts = blocks[t]
        for c in opts:
            extra = tuple(zip(range(i,i+k),c))
            if all(((A[a]>>b)&1)==((dual[u]&v).bit_count()%2)
                   for a,u in extra for b,v in prev+extra):
                if extend(t+1,prev+extra):
                    return True
        return False
    return extend(0,())

@cache
def unipot(n):
    if n==0:
        return [((),(),Q(1))]
    groups = defaultdict(list)
    for k in range(1,n+1):
        for r in (1,2):
            h = k*r
            if h>n or h%2:
                continue
            for A,am in atoms(k,r):
                for rest,B,bm in unipot(n-h):
                    if rest and rest[0]>k:
                        continue
                    s = (k,)*r+rest
                    F = join(A,B)
                    a = s.count(k)
                    diag = any(F[i*k] & (1<<(i*k+k-1)) for i in range(a))
                    if diag != (r==1):
                        continue
                    # Number of eligible maximal summands, all isometry
                    # types combined. Divide out that exact multiplicity.
                    if r==1:
                        count = 1<<(n-k)
                    else:
                        numerator = ((1<<n)-(1<<(n-a)))*(1<<(n-1))
                        count,rem = divmod(numerator,gl_local(k,2))
                        assert not rem
                    weight = am*bm/count
                    for i,(old,w) in enumerate(groups[s]):
                        if isometric(s,F,old):
                            groups[s][i] = (old,w+weight)
                            break
                    else:
                        groups[s].append((F,weight))
    ans = [(s,F,w) for s,rows in groups.items() for F,w in rows]
    assert sum(w for _,_,w in ans)*sp(n//2)==2**(n*n//2)
    assert all(w.numerator==1 for _,_,w in ans)
    return ans

def polymul(f,g):
    v = 0
    for i in bits(g):
        v ^= f<<i
    return v

def rem(f,g):
    while f.bit_length()>=g.bit_length():
        f ^= g<<(f.bit_length()-g.bit_length())
    return f

def reciprocal(f):
    return int(bin(f)[2:][::-1],2)

@cache
def block(f,k):
    p = 1
    for _ in range(k):
        p = polymul(p,f)
    n = p.bit_length()-1
    c = p^(1<<n)
    C = tuple(2<<i for i in range(n-1))+(c,)
    if f==reciprocal(f):
        _,bs = forms(C)
        for i in range(1,1<<len(bs)):
            F = form_at(bs,i,n)
            if len(pivots(F))==n:
                return C,F
        raise ArithmeticError("missing self-dual cyclic form")
    inv = ((1<<(n-1))^(c>>1),)+tuple(1<<i for i in range(n-1))
    invT = tuple(sum(((x>>i)&1)<<j for j,x in enumerate(inv)) for i in range(n))
    F = tuple(1<<(n+i) for i in range(n))+tuple(1<<i for i in range(n))
    return join(C,invT),F

def parts(a,b):
    if not a:
        yield ()
    for k in range(1,min(a,b)+1):
        for rest in parts(a-k,k):
            yield (k,)+rest

def classes(m):
    n = 2*m
    levels = defaultdict(list)
    levels[0] = [((),(),Q(1))]
    irr = []
    for deg in range(1,n+1):
        for f in range((1<<deg)+1,1<<(deg+1),2):
            if any(rem(f,h)==0 for h in irr if 2*(h.bit_length()-1)<=deg):
                continue
            irr.append(f)
            fr = reciprocal(f)
            if f==3 or f>fr:
                continue
            unitary = f==fr
            dim = deg if unitary else 2*deg
            if dim>n:
                continue
            q = 2**(dim//2)
            old = {j:list(v) for j,v in levels.items()}
            for a in range(1,n//dim+1):
                for s in parts(a,a):
                    power = sum(min(i,j) for i in s for j in s)
                    cent = Q(q**power)
                    for mult in Counter(s).values():
                        for j in range(1,mult+1):
                            cent *= 1-Q((-1)**j if unitary else 1,q**j)
                    assert cent.denominator==1
                    C = F = ()
                    for k in s:
                        A,B = block(f,k)
                        C,F = join(C,A),join(F,B)
                    for j,rows in old.items():
                        if j+a*dim<=n:
                            levels[j+a*dim].extend((join(X,C),join(Y,F),w/cent)
                                                  for X,Y,w in rows)
    for j,rows in levels.items():
        for s,B,u in unipot(n-j):
            for C,F,w in rows:
                yield join(jordan(s),C),join(B,F),u*w

def fixed(C,F):
    n = len(C)
    g,dual = span(C),span(F)
    E = [v for v,x in enumerate(g) if v==x]
    base = tuple(pivots(E).values())
    nonrad = sum(any((dual[v]&b).bit_count()%2 for b in base) for v in E)
    t1 = nonrad*len(E)//2
    t2 = t3 = 0
    for v,x in enumerate(g):
        if (dual[v]&x).bit_count()%2:
            t2 += g[x]==v
            t3 += g[x]==(v^x)
    assert t1%6==t2%2==t3%3==0
    return t1//6+t2//2+t3//3

def run(m):
    G = sp(m)
    hist = Counter()
    missing = Counter()
    nc = 0
    for C,F,w in classes(m):
        assert len(C)==len(F)==2*m and w.numerator==1 and G%w.denominator==0
        f = fixed(C,F)
        hist[f] += G//w.denominator
        if not f:
            missing[w.denominator] += 1
        nc += 1
    assert sum(hist.values())==sum(f*s for f,s in hist.items())==G
    D = hist[0]
    print("rank, planes, classes, unmarked classes:",m,max(hist),nc,missing.total())
    print("group order, D, delta, 325D-89|G|:",G,D,Q(D,G),325*D-89*G)
    print("unmarked (centralizer order, number of classes):",sorted(missing.items()))

run(m)
```
