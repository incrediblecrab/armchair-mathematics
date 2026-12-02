```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

# Close the boundary q=2. At k=2 the wing is free on five elements
# (the mark is a coloop); at k=3 its rank-five truncation is U_{5,7}.
# Pair the latter with the full Newton parameter grid in either role.
O, I, T = (0,), (1,), (5,)

@cache
def wing(q, k, central):
    if q == 2:
        assert k == 3
        return {(r,): (2 if r == 5 else 0 if r == 4 else 1,
                       {(s,): (1 if s == r else comb(6 if r == 5 else r, s))
                        for s in range(r+1)}) for r in range(6)}

    n = q*k
    # (multiplicity, size after deletion, through mark, matched off-line points)
    classes = ([(k,q,1,0), (q*q,k,0,k*(q-1))] if central else
               [(1,q,1,0), (k-1,q+1,0,q-1+(q*(k-2) if k>=4 else 0)),
                (q,k-1,1,0), (q*(q-1),k,0,q-1+((k-1)*(k-2) if k>=4 else 0))])
    rays = [(z,m) for z,m,p,e in classes if p and m>=3]
    bad = sum(z*comb(m,2) for z,m in rays)
    M = Counter({O:1, I:n, T:1, (2,1):bad, (2,0):comb(n,2)-bad})
    tri, arc = comb(n,3), comb(n,4)
    incid = sum(z*comb(m,2)*comb(n-m,2) for z,m in rays)
    for z,m,p,e in classes:
        if m < 3:
            continue
        tri -= z*comb(m,3)
        arc -= z*(comb(m,4)+comb(m,3)*(n-m))
        incid -= z*e*comb(m-1,2)
        M[3,'L',p,m] += z
        M[4,'L',p,m,0] += z*(n-m-e)
        M[4,'L',p,m,1] += z*e
    t1 = sum(z*comb(m,2)*(n-m) for z,m in rays)
    a2, rem = divmod(bad**2-sum(z*comb(m,2)**2 for z,m in rays),2)
    assert rem == 0
    M[3,'T',1], M[3,'T',0] = t1, tri-t1
    M[4,'Q',2], M[4,'Q',1], M[4,'Q',0] = a2, incid-2*a2, arc-incid+a2
    assert min(M.values()) >= 0
    M = +M
    out = {}
    for F in M:
        r = F[0]
        D = {O:1,F:1}
        if r == 5:
            D = dict(M)
        elif r == 2:
            D[I] = 2
        elif r in (3,4):
            if F[1] == 'T':
                size, edges = 3,F[2]
            elif F[1] == 'Q':
                size, edges = 4,F[2]
                D[3,'T',1], D[3,'T',0] = 2*edges,4-2*edges
            else:
                p,m = F[2:4]
                size, edges = m+(r==4), comb(m,2) if p else 0
                if r == 4:
                    edges += F[4]
                    t1 = comb(m,2) if p else F[4]*(m-1)
                    D[3,'L',p,m] = 1
                    D[3,'T',1], D[3,'T',0] = t1,comb(m,2)-t1
            D[I] = size
            D[2,1], D[2,0] = edges,comb(size,2)-edges
        if F == T or (r in (3,4) and F[1]=='L' and F[2]):
            s = 2
        elif r == 4 or (r == 2 and F[1]) or (F[:2]==(3,'T') and F[2]):
            s = 0
        else:
            s = 1
        assert all(m>=0 and (m==0 or a in M) for a,m in D.items())
        out[F] = s,{a:m for a,m in D.items() if m}
    return out

@cache
def direct(a,b):
    U,V = wing(*a,True),wing(*b,False)
    pairs = sorted((f[0]+g[0]-(s==t==2),f,g)
                   for f,(s,_) in U.items() for g,(t,_) in V.items()
                   if (s,t) not in ((0,2),(2,0)))
    idx = {(f,g):i for i,(r,f,g) in enumerate(pairs)}
    rows = []
    for j,(r,f,g) in enumerate(pairs):
        row = []
        for u,m in U[f][1].items():
            for v,n in V[g][1].items():
                i = idx.get((u,v))
                if i is not None and i != j:
                    d = r-pairs[i][0]
                    assert d>0
                    row.append((i,m*n,d))
        rows.append(row)
    N = {i:m for i,m,_ in rows[-1]}
    N[len(rows)-1] = 1
    # Sum A H*=Z over lower flats of each type, working in Z[x]/x^10.
    h = [[0]*10 for _ in pairs]
    for j,(r,f,g) in enumerate(pairs):
        d = 9-r
        h[j][d] = (-1)**d*N[j]
    for j in reversed(range(len(rows))):
        vals = {}
        for i,m,d in rows[j]:
            if d not in vals:
                vals[d] = [(-1)**d*sum(h[j][max(0,k-d):k+1]) for k in range(10)]
            for k,v in enumerate(vals[d]):
                h[i][k] -= m*v
    H = h[0]
    assert H[9]==0 and H[:9]==H[:9][::-1]
    G = []
    for i in range(5):
        G.append(H[i]-sum(c*comb(8-2*j,i-j) for j,c in enumerate(G)))
    return tuple(G)

# Independent small check: use only Veronese columns, finite-field rank,
# the 2-sum rank formula, single-element flat tests, and Theorem 4.9.
def rank_table(q,k,central):
    c = (0,0,1)
    dirs = ([(1,i) for i in range(q)]+[(0,1)])[:k]
    p = c if central else (1,0,0)
    pts = [s for s in [c]+[(u,v,w) for u,v in dirs for w in range(q)] if s!=p]+[p]
    cols = [(u*u,v*v,w*w,u*v,u*w,v*w) for u,v,w in pts]
    bases,rks = [()], [0]
    for S in range(1,1<<len(pts)):
        bit = S & -S
        B = bases[S^bit]
        v = [x%q for x in cols[bit.bit_length()-1]]
        for j,row in B:
            z = v[j]
            if z:
                v = [(x-z*y)%q for x,y in zip(v,row)]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            inv = pow(v[j],-1,q)
            B = tuple(sorted(B+((j,tuple((x*inv)%q for x in v)),)))
        bases.append(B)
        rks.append(min(5,len(B)))
    m = 1<<(len(pts)-1)
    assert rks[m-1] == rks[-1] == 5
    return rks[:m],[rks[i]==rks[i+m] for i in range(m)]

def brute(a,b):
    A,sa = rank_table(*a,True)
    B,sb = rank_table(*b,False)
    rk = [r+t-(s and u) for t,u in zip(B,sb) for r,s in zip(A,sa)]
    E = len(rk)-1
    W = 9*E.bit_length().bit_length()+1
    flags = {0:1}
    for S in range(1,E+1):
        left = E^S
        while left:
            bit = left & -left
            if rk[S|bit] == rk[S]:
                break
            left ^= bit
        else:
            sub,z = (S-1)&S,1
            while sub:
                z += flags.get(sub,0)
                sub = (sub-1)&S
            flags[S] = z if S==E else z << (W*(1<<(rk[S]-1)))
    h = [(flags[E]>>(W*i))% (1<<W) for i in range(256)]
    for j in range(8):
        for i in range(256):
            if i&(1<<j):
                h[i] -= h[i^(1<<j)]
    g = [0]*5
    for i in range(128):
        if not i&(i<<1):
            g[i.bit_count()] += h[255^i]
    return len(flags),tuple(g)

small = (2,3)
y = sp.Symbol('y')
for a,b in [(small,small),(small,(3,2)),((3,2),small),((3,2),(3,2))]:
    nf,g = brute(a,b)
    assert g == direct(a,b)
    Q = sp.Poly.from_list(list(g[::-1]),gens=y).sqf_part()
    print("explicit rank-table flats, gamma, squarefree degree, negative roots:",
          a,b,nf,g,Q.degree(),Q.count_roots(-sp.oo,0),flush=True)

probes = [(0,1,1),(-1,32,-1),(-1,4,1),(-1,1,-1),(-32,1,1)]
def signed(g):
    return [s*sum(c*p**i*d**(4-i) for i,c in enumerate(g)) for p,d,s in probes]
print("q=2 on both sides: signed D^4 G at probes",signed(direct(small,small)))
for small_left in (True,False):
    coefficients = []
    constants = []
    def val(reg,i,j):
        k = reg if reg<4 else 4+i
        t = (3+j if reg<4 else k-1+j,k)
        return direct(small,t) if small_left else direct(t,small)
    for reg,I,J in [(2,0,4),(3,0,4),(4,8,4)]:
        coeff = {}
        for i in range(I+1):
            for j in range(J+1):
                g = tuple(sum((-1)**(i-u+j-v)*comb(i,u)*comb(j,v)*val(reg,u,v)[l]
                              for u in range(i+1) for v in range(j+1)) for l in range(5))
                coeff[i,j] = g
                if any(g):
                    coefficients.append(signed(g))
                if i==j==0:
                    constants.append(signed(g))
        u,v = (10 if I else 0),8
        assert val(reg,u,v)==tuple(sum(comb(u,i)*comb(v,j)*g[l]
                                       for (i,j),g in coeff.items()) for l in range(5))
    print("q=2 side", "central" if small_left else "noncentral",
          "nonzero Newton vectors",len(coefficients),
          "signed minima",list(map(min,zip(*coefficients))),
          "constant minima",list(map(min,zip(*constants))),flush=True)
```
