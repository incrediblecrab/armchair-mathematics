```python
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

# Counts by deletion-flat type. Each line class records:
# number of lines, deletion size, contains mark, number of matched off-line points.
def profile(q, k, central):
    n = q*k
    if central:
        lines = [(k,q,1,0), (q*q,k,0,k*(q-1))]
    else:
        lines = [(1,q,1,0),
                 (k-1,q+1,0,q-1+(q*(k-2) if k>=4 else 0)),
                 (q,k-1,1,0),
                 (q*(q-1),k,0,q-1+((k-1)*(k-2) if k>=4 else 0))]
    bot, pt, top = (0,), (1,), (5,)
    M = Counter({bot:1, pt:n, top:1})
    rays = [(z,m) for z,m,p,e in lines if p and m>=3]
    bad = sum(z*comb(m,2) for z,m in rays)
    M[2,1], M[2,0] = bad, comb(n,2)-bad
    tri, arc = comb(n,3), comb(n,4)
    incid = sum(z*comb(m,2)*comb(n-m,2) for z,m in rays)
    for z,m,p,e in lines:
        if m < 3:
            continue
        tri -= z*comb(m,3)
        arc -= z*(comb(m,4)+comb(m,3)*(n-m))
        incid -= z*e*comb(m-1,2)
        M[3,'L',p,m] += z
        M[4,'L',p,m,0] += z*(n-m-e)
        M[4,'L',p,m,1] += z*e
    tri1 = sum(z*comb(m,2)*(n-m) for z,m in rays)
    arc2, rem = divmod(bad**2-sum(z*comb(m,2)**2 for z,m in rays), 2)
    assert rem == 0
    M[3,'T',1], M[3,'T',0] = tri1, tri-tri1
    M[4,'Q',2], M[4,'Q',1], M[4,'Q',0] = arc2, incid-2*arc2, arc-incid+arc2
    assert min(M.values()) >= 0
    M = +M
    flags = {}
    for F in sorted(M, key=lambda a:a[0]):
        r = F[0]
        if r == 0:
            flags[F] = {(1,):1}
            continue
        D = {bot:1}
        if r == 5:
            D = {t:m for t,m in M.items() if t != top}
        elif r == 2:
            D[pt] = 2
        elif r >= 3:
            if F[1] == 'T':
                size, edges = 3, F[2]
            elif F[1] == 'Q':
                b = F[2]
                size, edges = 4, b
                D[3,'T',1], D[3,'T',0] = 2*b,4-2*b
            else:
                p,m = F[2:4]
                size = m+(r==4)
                edges = comb(m,2) if p else 0
                if r == 4:
                    cross = F[4]
                    edges += cross
                    t1 = comb(m,2) if p else cross*(m-1)
                    D[3,'L',p,m] = 1
                    D[3,'T',1], D[3,'T',0] = t1,comb(m,2)-t1
            D[pt] = size
            D[2,1], D[2,0] = edges,comb(size,2)-edges
        if r == 5 or (r in (3,4) and F[1]=='L' and F[2]):
            s = 2
        elif r==4 or (r==2 and F[1]) or (F[:2]==(3,'T') and F[2]):
            s = 0
        else:
            s = 1
        wordend = (3*r+s,)
        h = Counter()
        for t,m in D.items():
            if m:
                for word,v in flags[t].items():
                    h[word+wordend] += m*v
        flags[F] = h
    return flags[top]

# Newton basis for q=3+t at k=2,3 and for k=4+s, q=k-1+t.
# In q,k separately the flag counts have degree at most four:
# a largest proper flat is a point, pair, triple, four-arc, line,
# or line + point. In the last two cases its internal flag count
# has degree at most two in the line size. Thus after substitution
# the degrees in s,t are at most 8,4, respectively.
def sample(reg,i,j):
    k = reg if reg < 4 else 4+i
    return (3+j if reg < 4 else k-1+j), k

@lru_cache(None)
def P(q,k,c):
    return profile(q,k,c)

degrees = [(2,0,4),(3,0,4),(4,8,4)]
keys = sorted({w for reg,I,J in degrees for i in range(I+1)
               for j in range(J+1) for c in (0,1)
               for w in P(*sample(reg,i,j),c)})
def vec(q,k,c):
    p = P(q,k,c)
    return np.array([p[w] for w in keys],dtype=object)
def basis(c):
    B, names = [], []
    for reg,I,J in degrees:
        grid = np.array([[vec(*sample(reg,i,j),c) for j in range(J+1)]
                         for i in range(I+1)],dtype=object)
        block = {}
        for i in range(I+1):
            row = grid[0]
            for j in range(J+1):
                v = row[0]
                if any(v):
                    B.append(v)
                    names.append((reg,i,j))
                    block[i,j] = v
                row = np.diff(row,axis=0)
            grid = np.diff(grid,axis=0)
        for u,v in [(11 if I else 0,7),(15 if I else 0,12)]:
            check = sum(comb(u,i)*comb(v,j)*b for (i,j),b in block.items())
            assert np.array_equal(check,vec(*sample(reg,u,v),c))
    return np.array(B,dtype=object),names
B, bn = basis(True)
C, cn = basis(False)

# A^-1 Z, expanded into strict chains. Project a chain to both wings
# and discard repeats. For fixed projected words each interleaving is
# a grid path. Internal edges have signed weight U_d; the last has
# signed weight U_(d-1). The integer returned is D^8 times its gamma
# contribution at p/D, where U_0=U_1=1 and U_j=U_(j-1)-y U_(j-2).
def kernel(p,D):
    u = [1,D]
    for j in range(2,10):
        u.append(D*u[-1]-p*D*u[-2])
    def entry(a,b):
        grid, rk = {}, {}
        for i,A in enumerate(a):
            r,s = divmod(A,3)
            for j,Bb in enumerate(b):
                t,v = divmod(Bb,3)
                if (s,v) in ((0,2),(2,0)):
                    continue
                R = r+t-(s==v==2)
                rk[i,j] = R
                if i==j==0:
                    grid[i,j] = 1
                    continue
                last = (i==len(a)-1 and j==len(b)-1)
                val = 0
                for h in ((i-1,j),(i,j-1),(i-1,j-1)):
                    if h in grid:
                        d = R-rk[h]
                        assert d>0, (a,b,(i,j),h)
                        val += (1 if d%2 else -1)*u[d-last]*grid[h]
                grid[i,j] = val
        return grid[len(a)-1,len(b)-1]
    K = np.empty((len(keys),len(keys)),dtype=object)
    for i,a in enumerate(keys):
        for j in range(i+1):
            K[i,j] = K[j,i] = entry(a,keys[j])
    return K

known = {
    ((3,2),(3,2)):(57,17838,316942,758501,147793),
    ((3,2),(11,12)):(83334350,20589163315,321237620334,694341503029,123948459098),
    ((11,12),(3,2)):(82775550,18322525479,274288702533,578304037176,101428987442),
    ((11,12),(11,12)):(87972946242500,20543286670412571,307129145410328998,639514629102958283,110320422084822148)
}
print("projected words",len(keys),"nonzero Newton vectors",len(bn),len(cn),flush=True)
for p,D,sign in [(0,1,1),(-1,32,-1),(-1,4,1),(-1,1,-1),(-32,1,1)]:
    K = kernel(p,D)
    for (a,b),g in known.items():
        assert vec(*a,1)@K@vec(*b,0) == sum(v*p**i*D**(8-i) for i,v in enumerate(g))
    V = sign*(B@K@C.T)
    neg = [(bn[i],cn[j],V[i,j]) for i,j in zip(*np.where(V<0))]
    constants = [V[i,j] for i,a in enumerate(bn) for j,b in enumerate(cn)
                 if a[1:]==b[1:]==(0,0)]
    print((p,D),"min signed",V.min(),"positive/zero/negative",
          (V>0).sum(),(V==0).sum(),len(neg),"min constant",min(constants),
          "negative examples",neg[:3],flush=True)
```
