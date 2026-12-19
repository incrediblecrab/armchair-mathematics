```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from fractions import Fraction as Q
from math import prod

m = 6

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def span(C):
    a = [0]
    for c in C:
        a += [v ^ c for v in a]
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

def sp(k):
    return 2**(k*k)*prod(4**i-1 for i in range(1,k+1))

@cache
def jordan(s):
    C = []
    for k in s:
        for j in range(k):
            C.append((1 if j==k-1 else 3) << len(C))
    return tuple(C)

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
                if a!=b:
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
        rows = [0]*n
        for t in bits(x):
            a,b = e[t]
            rows[a] ^= 1<<b
            rows[b] ^= 1<<a
        basis.append(tuple(rows))
    return tuple(e[t] for t in free), tuple(basis)

def form_at(bs,x,n):
    b = [0]*n
    for i in bits(x):
        b = [u^v for u,v in zip(b,bs[i])]
    return tuple(b)

def local(k,r):
    return 2**((k-1)*r*r)*prod(2**r-2**j for j in range(r))

@cache
def atoms(k,r):
    n = k*r
    if n%2:
        return ()
    free,bs = forms(jordan((k,)*r))
    gens = []
    for a in range(r):
        for b in range(r):
            for j in range(int(a==b),k):
                M = [1<<i for i in range(n)]
                for h in range(k-j):
                    M[a*k+h] ^= 1<<(b*k+h+j)
                images = []
                for F in bs:
                    def entry(i,l):
                        return sum((F[u]&M[l]).bit_count() for u in bits(M[i]))%2
                    images.append(sum(entry(i,l)<<v for v,(i,l) in enumerate(free)))
                gens.append(span(images))
    seen = set()
    out = []
    for x in range(1<<len(bs)):
        if x in seen:
            continue
        F = form_at(bs,x,n)
        if len(pivots(F))!=n:
            continue
        if any(F[i*k] & (1<<(i*k+k-1)) for i in range(r)) != (r==1):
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
        out.append((F,Q(len(orb),local(k,r))))
    return tuple(out)

@cache
def chains(s):
    n = sum(s)
    N = span(tuple(c^(1<<i) for i,c in enumerate(jordan(s))))
    depth = [h for k in s for h in range(k)]
    ht = [n]+[min(depth[i] for i in bits(v)) for v in range(1,1<<n)]
    out, heights = [], []
    for v in range(1<<n):
        ch = []
        h = 1
        while v:
            ch.append(v)
            h = 16*h + ht[v]
            v = N[v]
        out.append(tuple(ch))
        heights.append(h)
    return out, heights

@lru_cache(maxsize=64)
def colors(s,F):
    n = sum(s)
    dual = span(F)
    ch, heights = chains(s)
    col = tuple((heights[v]<<n) | sum(((dual[v]&u).bit_count()%2)<<j
                                       for j,u in enumerate(c))
                for v,c in enumerate(ch))
    return col,Counter(col)

@cache
def coordinate_mask(n,i):
    h = 1<<i
    return ((1<<(1<<n))-1)//((1<<(2*h))-1)*(((1<<h)-1)<<h)

@cache
def dot_mask(n,row):
    if not row:
        return 0
    b = row & -row
    return coordinate_mask(n,b.bit_length()-1) ^ dot_mask(n,row^b)

def isometric(s,A,B):
    if A==B:
        return True
    ca,ha = colors(s,A)
    cb,hb = colors(s,B)
    if ha!=hb:
        return False
    n = sum(s)
    dual = span(B)
    ch,_ = chains(s)
    roots = []
    i = 0
    for k in s:
        roots.append(i)
        i += k
    top = sum(1<<i for i in roots)
    target = dict.fromkeys((ca[1<<i] for i in roots),0)
    for v,c in enumerate(cb):
        if c in target:
            target[c] |= 1<<v
    domains = {i:target[ca[1<<i]] for i in roots}

    def extend(dom,independent,path):
        if not dom:
            cols = [0]*n
            for i,c in path:
                cols[i:i+len(c)] = c
            return all(((dual[u]&v).bit_count()&1)==((A[a]>>b)&1)
                       for a,u in enumerate(cols) for b,v in enumerate(cols))
        i = min(dom,key=lambda j:dom[j].bit_count())
        rest = dom.copy()
        options = rest.pop(i)
        preferred = options & (1<<(1<<i))
        for pool in (preferred,options^preferred):
            for y in bits(pool):
                reduced = y & top
                while reduced and reduced.bit_length() in independent:
                    reduced ^= independent[reduced.bit_length()]
                if not reduced:
                    continue
                c = ch[y]
                ds = rest.copy()
                for j,mask in rest.items():
                    for a,z in enumerate(c,i):
                        ones = dot_mask(n,dual[z])
                        mask &= ones if (A[a]>>j)&1 else ~ones
                    if not mask:
                        break
                    ds[j] = mask
                else:
                    ind = independent.copy()
                    ind[reduced.bit_length()] = reduced
                    if extend(ds,ind,path+[(i,c)]):
                        return True
        return False
    return extend(domains,{},[])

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
                    if any(F[i*k] & (1<<(i*k+k-1)) for i in range(a)) != (r==1):
                        continue
                    if r==1:
                        count = 1<<(n-k)
                    else:
                        count,rem = divmod(((1<<n)-(1<<(n-a)))*(1<<(n-1)),local(k,2))
                        assert not rem
                    w = am*bm/count
                    for i,(old,weight) in enumerate(groups[s]):
                        if isometric(s,F,old):
                            groups[s][i] = (old,weight+w)
                            break
                    else:
                        groups[s].append((F,w))
    ans = [(s,F,w) for s,rows in groups.items() for F,w in rows]
    assert sum(w for _,_,w in ans)*sp(n//2)==2**(n*n//2)
    assert all(w.numerator==1 for _,_,w in ans)
    print("verified unipotent dimension, classes:",n,len(ans),flush=True)
    return ans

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
        old,p = p,0
        for j in bits(f):
            p ^= old<<j
    n = p.bit_length()-1
    c = p^(1<<n)
    C = tuple(2<<i for i in range(n-1))+(c,)
    if f==reciprocal(f):
        _,bs = forms(C)
        for i in range(1,1<<len(bs)):
            F = form_at(bs,i,n)
            if len(pivots(F))==n:
                return C,F
        raise ArithmeticError("missing cyclic form")
    inv = ((1<<(n-1))^(c>>1),)+tuple(1<<i for i in range(n-1))
    invT = tuple(sum(((v>>i)&1)<<j for j,v in enumerate(inv)) for i in range(n))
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
                    cent = Q(q**sum(min(i,j) for i in s for j in s))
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
    assert len(pivots(F))==n
    assert all(((dual[u]&v).bit_count()&1)==((F[i]>>j)&1)
               for i,u in enumerate(C) for j,v in enumerate(C))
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

G = sp(m)
degree = (4**m-1)*2**(2*m-1)//6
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
assert hist[degree]==1 and max(hist)==degree
assert sum(hist.values())==sum(f*s for f,s in hist.items())==G
D = hist[0]
print("rank, planes, classes, unmarked classes:",m,degree,nc,missing.total())
print("group order, D, delta, 325D-89|G|:",G,D,Q(D,G),325*D-89*G)
print("unmarked (centralizer order, number of classes):",sorted(missing.items()))
```
