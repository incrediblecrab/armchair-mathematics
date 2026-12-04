```python
from itertools import product
from math import gcd
from collections import Counter

# Independent direct checks in more almost-simple families. Work on small
# natural permutation domains; the searched degree is the T-class size,
# not the size of the natural domain. Enumerate diagonal and field cosets.
abc = bytes(range(256))
def tab(x):
    return x + abc[len(x):]
def inverse(x):
    y = bytearray(len(x))
    for i, j in enumerate(x):
        y[j] = i
    return bytes(y)
def cc(y):
    return inverse(y), tab(y)
def conj(c, x):
    return c[0].translate(tab(x)).translate(c[1])
def closure(gens, m, limit):
    vals = [abc[:m]]
    seen = set(vals)
    tabs = list(map(tab, gens))
    for x in vals:
        for h in tabs:
            y = x.translate(h)
            if y not in seen:
                seen.add(y)
                vals.append(y)
                if len(vals) > limit:
                    raise ValueError("generator order exceeds expected order")
    return vals

def proper_block(actions):
    n = len(actions[0])
    done = bytearray(n*n)
    for b in range(1, n):
        if done[b]:
            continue
        todo = [b]
        done[b] = 1
        par = list(range(n))
        def root(i):
            while par[i] != i:
                par[i] = par[par[i]]
                i = par[i]
            return i
        for v in todo:
            i,j = divmod(v,n)
            par[root(i)] = root(j)
            for a in actions:
                h,k = a[i],a[j]
                w = min(h,k)*n + max(h,k)
                if not done[w]:
                    done[w] = 1
                    todo.append(w)
        k = sum(root(i)==root(0) for i in range(n))
        if k != n:
            return k
    return None

def test_dense(table):
    n = len(table)
    goal = list(range(n))
    assert all(sorted(v)==goal for v in table) and all(sorted(v)==goal for v in zip(*table))
    rows = [1<<i for i in goal]
    for i in goal:
        rows[table[0][i]] ^= 1<<i
        rows[table[i][0]] ^= 1<<i
    piv = {}
    for r in rows+[1]:
        while r:
            k = r.bit_length()-1
            if k not in piv:
                piv[k] = r
                break
            r ^= piv[k]
    dim = n-len(piv)
    if dim > 14:
        print("NOT EXHAUSTED: kernel dimension",dim)
        return
    words = [0]
    for i in goal:
        if i not in piv:
            v = 1<<i
            for k in sorted(piv):
                if (piv[k]&v).bit_count()%2:
                    v ^= 1<<k
            words += [u^v for u in words]
    count = hits = 0
    for v in words:
        if v.bit_count() != (n-1)//2:
            continue
        count += 1
        u = [0]+[2*((v>>i)&1)-1 for i in range(1,n)]
        sq = [0]*n
        for i,row in enumerate(table):
            for j,k in enumerate(row):
                sq[k] += u[i]*u[j]
        if sq == u:
            assert sum(u)==0 and any(u)
            hits += 1
            print("WITNESS: table, u, square",table,u,sq)
    print("kernel dimension, required-weight count, matches", dim,count,hits)

def scan(name, gens, size, sectors):
    T = closure(gens,len(gens[0]),size)
    assert len(T)==size
    H = list(map(cc,gens))
    stat = Counter()
    for label,rep in sectors:
        rt = tab(rep)
        pool = {x.translate(rt) for x in T}
        assert len(pool)==size
        nsum = 0
        while pool:
            s = min(pool)
            pool.remove(s)
            X = [s]
            for x in X:
                for h in H:
                    y = conj(h,x)
                    if y in pool:
                        pool.remove(y)
                        X.append(y)
            n = len(X)
            nsum += n
            stat["all sector classes"] += 1
            if not (65<=n<=513 and n%4==1):
                continue
            ix = {x:i for i,x in enumerate(X)}
            acts = [[ix[conj(h,x)] for x in X] for h in H+[cc(s)]]
            b = proper_block(acts)
            cols = list(map(cc,X))
            row = [ix[conj(y,s)] for y in cols]
            im = len(set(row))
            coll = next(((row.index(v),i,v) for i,v in enumerate(row) if row.index(v)<i),None)
            print(name,label,"representative",s.hex(),"n",n,"block",b,"row image",im,"collision",coll,flush=True)
            stat["eligible"] += 1
            stat["primitive"] += b is None
            stat["primitive latin"] += b is None and im==n
            if b is None and im==n:
                test_dense([[ix[conj(y,x)] for y in cols] for x in X])
        assert nsum==size
    print(name,"SUMMARY",dict(stat),flush=True)

def cyc(m,*cycles):
    x = list(range(m))
    for c in cycles:
        for i,j in enumerate(c):
            x[j-1] = c[(i+1)%len(c)]-1
    return bytes(x)
for m in (11,12):
    gs = [cyc(m,tuple(range(1,12))),cyc(m,(3,7,11,8),(4,10,5,6))]
    if m==12:
        gs.append(cyc(m,(1,12),(2,11),(3,6),(4,8),(5,9),(7,10)))
    scan("M"+str(m)+" inner",gs,7920 if m==11 else 95040,[("inner",abc[:m])])

# PSp(4,3) and its diagonal extension. Natural domain: projective lines.
P = [x for x in product(range(3),repeat=4) if next((a for a in x if a),0)==1]
idx = {x:i for i,x in enumerate(P)}
def pn(v):
    a = next(a for a in v if a)
    return tuple(a*b%3 for b in v)
def sp_perm(fun):
    return bytes(idx[pn(fun(x))] for x in P)
def transvection(v):
    def act(x):
        b = x[0]*v[2]+x[1]*v[3]-x[2]*v[0]-x[3]*v[1]
        return tuple((a+b*c)%3 for a,c in zip(x,v))
    return sp_perm(act)
dirs = [tuple(int(i==j) for i in range(4)) for j in range(4)]+[(1,1,0,0)]
sim = sp_perm(lambda x:(x[0],x[1],-x[2]%3,-x[3]%3))
scan("PSp(4,3)",list(map(transvection,dirs)),25920,[("inner",abc[:40]),("diagonal",sim)])

def unitary(q):
    p = 2 if q==4 else q
    Q = q*q
    if p==2:
        def add(a,b): return a^b
        def mul(a,b):
            c = 0
            while b:
                if b&1: c ^= a
                b >>= 1
                a <<= 1
                if a&16: a ^= 19
            return c
    else:
        d = next(k for k in range(2,p) if pow(k,(p-1)//2,p)!=1)
        def add(a,b): return (a%p+b%p)%p+p*((a//p+b//p)%p)
        def mul(a,b):
            h,k = a%p,a//p
            t,u = b%p,b//p
            return (h*t+d*k*u)%p+p*((h*u+k*t)%p)
    A = [[add(i,j) for j in range(Q)] for i in range(Q)]
    M = [[mul(i,j) for j in range(Q)] for i in range(Q)]
    def power(x,n):
        a = 1
        for _ in range(n):
            a = M[a][x]
        return a
    neg = [a.index(0) for a in A]
    inv = [0]+[row.index(1) for row in M[1:]]
    bar = [power(x,q) for x in range(Q)]
    def normalize(v):
        a = inv[next(x for x in v if x)]
        return tuple(M[a][x] for x in v)
    def isotropic(v):
        x,y,z = v
        return A[A[M[x][bar[z]]][M[z][bar[x]]]][M[y][bar[y]]] == 0
    pts = [v for i in range(3) for tail in product(range(Q),repeat=2-i)
           if isotropic(v:=(0,)*i+(1,)+tail)]
    m = len(pts)
    assert m==q**3+1
    ix = {v:i for i,v in enumerate(pts)}
    def perm(fun):
        return bytes(ix[normalize(fun(*x))] for x in pts)
    roots = []
    for a,b in product(range(Q),repeat=2):
        if A[b][bar[b]]==neg[M[a][bar[a]]]:
            roots.append(perm(lambda x,y,z: (A[A[x][M[neg[bar[a]]][y]]][M[b][z]],A[y][M[a][z]],z)))
    assert len(roots)==q**3
    gens = []
    subgroup = {abc[:m]}
    for x in roots:
        if x not in subgroup:
            gens.append(x)
            subgroup = set(closure(gens,m,q**3))
    assert len(subgroup)==q**3
    gens.append(perm(lambda x,y,z:(z,neg[y],x)))
    diag = next(x for x in range(1,Q) if power(x,q+1)==1 and
                all(power(x,k)!=1 for k in range(1,q+1)))
    D = perm(lambda x,y,z:(x,M[diag][y],z))
    F = perm(lambda x,y,z:tuple(power(v,p) for v in (x,y,z)))
    f = abc[:m]
    sectors = []
    for j in range(4 if q==4 else 2):
        h = f
        for i in range(gcd(3,q+1)):
            sectors.append(((i,j),h))
            h = h.translate(tab(D))
        f = f.translate(tab(F))
    scan("PSU(3,%d)"%q,gens,q**3*(q**3+1)*(q*q-1)//gcd(3,q+1),sectors)

for q in (3,4,5):
    unitary(q)
```
