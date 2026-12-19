```python
import itertools
from collections import Counter
import numpy as np

# F4: 2 = omega, 3 = omega+1, omega^2 = omega+1.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (None,1,3,2)

def word(c):
    w = [1]
    for a in c[:-1]:
        w.append(inv[M[a][w[-1]]])
    h = inv[M[c[-1]][M[w[0]][w[-1]]]]
    return tuple(w + [M[h if i % 2 == 0 else inv[h]][a] for i,a in enumerate(w)])

def neighbor(fixed, color, new_left):
    k = len(fixed)-1
    v = [color] + [0]*k
    l,r = (v,fixed) if new_left else (fixed,v)
    for i in range(2,k+1):
        rhs = M[r[0]][l[i-2]] if i % 4 in (2,3) else M[l[0]][r[i-2]]
        v[i] = fixed[i] ^ rhs
        if new_left and i == 2:
            v[1] = v[2]
    return v

def encode(l,r,n):
    X = [[0]*n for _ in range(4)]  # 11,12,21,22
    X[0][0] = X[3][0] = 1
    X[1][1],X[2][1] = l[0],r[0]
    for d in range(2,n):
        if d % 2:
            X[1][d],X[2][d] = l[2*d-2],r[2*d-3]
        else:
            X[0][d],X[3][d] = r[2*d-2],l[2*d-3]
    return X

def shear(X,a,upper):
    for dst,src in ([(1,0),(3,2)] if upper else [(0,1),(2,3)]):
        for d in range(1,len(X[dst])):
            X[dst][d] ^= M[a][X[src][d-1]]

def graph_check(w,k,check_encoding=False,nonzero_start=False):
    n = len(w)//2
    l = [(i*i+i//3+1)%4 for i in range(k+1)] if nonzero_start else [0]*(k+1)
    l[2] = l[1]
    r = neighbor(l, 3 if nonzero_start else 0, False)
    start = l,r
    L,R = set(),set()
    if check_encoding:
        X = encode(l,r,n)
    for i,a in enumerate(w):
        assert a != 0
        upper = i % 2 == 0
        if upper:
            L.add(tuple(l))
            R.add(tuple(r))
            l = neighbor(r,l[0]^a,True)
        else:
            r = neighbor(l,r[0]^a,False)
        if check_encoding:
            shear(X,a,upper)
            assert X == encode(l,r,n)
    assert (l,r) == start and len(L) == len(R) == n
    return len(L),len(R)

# Independent scalar-coefficient recurrence in t for the path matching sums.
def path(c):
    f,g = [1],[1]
    for a in c:
        v = (f+[0]*max(0,len(g)+1-len(f)))[:]
        for j,b in enumerate(g):
            v[j+1] ^= M[a][b]
        f,g = v,f
    return f

def matching(c):
    f,g = path(c[:-1]),path(c[1:-2])
    for j,b in enumerate(g):
        f[j+1] ^= M[c[-1]][b]
    return tuple(f)

def normalize(c):
    return tuple(M[a][inv[c[-1]]] for a in c)

def canonical(c):
    return min(normalize(c[i:]+c[:i]) for i in range(len(c)))

# Two bits per coefficient. Multiplication by omega on (lo,hi) gives (hi,lo^hi).
lo,hi = np.uint32(0x55555555),np.uint32(0xaaaaaaaa)
def twice(v):
    return ((v & lo)<<1) ^ ((v & hi)>>1) ^ (v & hi)

def scale(v,a):
    if np.isscalar(a):
        if a == 1: return v
        d = twice(v)
        return d if a == 2 else d^v
    d = twice(v)
    return np.where(a==1,v,np.where(a==2,d,d^v))

def exhaust(n):
    # Fix c_n=1. Columns are all initial m-tuples; DFS enumerates the rest.
    m = min(9,n-2)
    cols = np.indices((3,)*m,dtype=np.uint8).reshape(m,-1)+1
    one = np.ones(cols.shape[1],dtype=np.uint32)
    f = oldf = g = oldg = one
    for i,a in enumerate(cols):
        f,oldf = f ^ (scale(oldf,a)<<2),f
        if i:
            g,oldg = g ^ (scale(oldg,a)<<2),g
    found = []
    def visit(tail,f,oldf,g,oldg):
        if m+len(tail) == n-2:
            # F: edges 1..n-2, G: edges 2..n-2.
            # Q(t) = F + t*c_(n-1)*oldF + t*G.
            target = f ^ (g<<2) ^ np.uint32(1)
            for a in (1,2,3):
                hits = np.flatnonzero(target == (scale(oldf,a)<<2))
                for j in hits:
                    found.append(tuple(map(int,cols[:,j]))+tail+(a,1))
            return
        for a in (1,2,3):
            visit(tail+(a,),f^(scale(oldf,a)<<2),f,g^(scale(oldg,a)<<2),g)
    visit((),f,oldf,g,oldg)
    return found

known = {
    11: ("003210011001","011001103211"),
    13: ("00331100331033","01100113300113"),
}
digits = lambda v: ''.join(map(str,v))
for n in (11,13,17):
    k = 2*n-4
    found = exhaust(n)
    orbits = Counter(canonical(c) for c in found)
    for c in found:
        assert matching(c) == (1,)+(0,)*(n//2)
    for c in orbits:
        graph_check(word(c),k)
    print("n",n,"normalized tested",3**(n-1),"normalized hits",len(found),
          "labeled hits",3*len(found),"rotation/scaling orbits",len(orbits),
          "normalized orbit-size histogram",dict(Counter(orbits.values())),flush=True)
    if n in known:
        a,b = known[n]
        cols = tuple(map(int,a+b[-2:0:-1]))
        inc = tuple(cols[i]^cols[(i+2)%(2*n)] for i in range(2*n))
        w = inc[:n]
        h = M[inc[n]][inv[w[0]]]
        c = tuple(inv[M[a][b]] for a,b in zip(w,w[1:]))+(inv[M[h][M[w[-1]][w[0]]]],)
        assert normalize(c) in found
        graph_check(inc,k,True)
        print("known join",n,"increments",digits(inc),"weights",digits(c),
              "matching",matching(c),flush=True)
    if orbits:
        c = min(orbits)
        w = word(c)
        graph_check(w,k,True,True)
        print("certificate",n,"weights",digits(c),"increments",digits(w),
              "matching",matching(c),"distinct L,R",graph_check(w,k,True),
              "projected distinct L,R",graph_check(w,k-1),flush=True)
```
