```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

V = range(6)  # 5 denotes infinity
tri = lambda *v: tuple(sorted(v))
T = {tri(5,i,(i+1)%5) for i in range(5)} | {
    tri(i,(i+1)%5,(i+3)%5) for i in range(5)}
O = sorted(set(combinations(V,3)) - T)
edges = {e:i for i,e in enumerate(combinations(V,2))}
group = []
for p in permutations(V):
    act = lambda t: tri(*(p[i] for i in t))
    if {act(t) for t in T} == T:
        group.append(tuple(O.index(act(t)) for t in O))
reps = []
for k in (3,4,5):
    unseen = set(combinations(range(10),k))
    while unseen:
        a = min(unseen)
        orb = {tuple(sorted(p[i] for i in a)) for p in group}
        assert orb <= unseen
        unseen -= orb
        reps.append((a,len(orb)))
print("omitted triangles by index:", O)
print("group size, orbit counts:", len(group), Counter(len(a) for a,_ in reps), flush=True)

def ranks(tris,p):
    cols = []
    for i,j,k in tris:
        u = (1 << edges[j,k]) | (1 << edges[i,j])
        v = 1 << edges[i,k]
        cols.append((u|v,0) if p == 2 else (u,v))
    n = len(cols)
    rk = np.empty(1<<n, dtype=np.int8)
    basis = [None]*15
    def visit(s,start,r):
        rk[s] = r
        for i in range(start,n):
            u,v = cols[i]
            while u|v:
                h = (u|v).bit_length()-1
                w = basis[h]
                if w is None:
                    basis[h] = (v,u) if v >> h else (u,v)
                    visit(s|(1<<i),i+1,r+1)
                    basis[h] = None
                    break
                a,b = w
                if p == 2:
                    u ^= a
                else:
                    if u >> h:
                        a,b = b,a
                    z1,z2 = ~(u|v),~(a|b)
                    u,v = (u&z2)|(a&z1)|(v&b), (v&z2)|(b&z1)|(u&a)
            else:
                visit(s|(1<<i),i+1,r)
    visit(0,0,0)
    return rk

def flats(rk):
    N = len(rk)
    good = np.ones(N,dtype=bool)
    for i in range(N.bit_length()-1):
        step = 1<<i
        z = rk.reshape(-1,2,step)
        assert np.all(z[:,1,:] >= z[:,0,:])
        good.reshape(-1,2,step)[:,0,:] &= z[:,1,:] != z[:,0,:]
    return [np.flatnonzero(good & (rk==j)).astype(np.int32)
            for j in range(int(rk[-1])+1)]

def chow(L,n):
    r = len(L)-1
    F = [np.zeros((len(layer),a+1),dtype=np.int64) for a,layer in enumerate(L)]
    F[0][0,0] = 1
    H = [0]*(r+1)
    for a in range(r+1):
        bound = int(np.abs(F[a]).max())*len(L[a])
        assert bound < 2**63
        d = r-a
        for j,c in enumerate(F[a].sum(axis=0)):
            H[d+j] += (-1)**d * int(c)
        if a == r:
            break
        # Boolean subset sums of F on flats of rank a.
        Z = np.zeros((1<<n,a+1),dtype=np.int64)
        Z[L[a]] = F[a]
        for i in range(n):
            B = Z.reshape(-1,2,1<<i,a+1)
            B[:,1,:,:] += B[:,0,:,:]
        for b in range(a+1,r+1):
            d = b-a
            assert int(np.abs(F[b]).max())+(d+1)*bound < 2**63
            term = Z[L[b]] * (-1)**(d+1)
            for j in range(d+1):
                F[b][:,j:j+a+1] += term
    assert H.pop() == 0 and H == H[::-1]
    G = []
    for i in range((r-1)//2+1):
        G.append(H[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(G)))
    return tuple(H),tuple(G)

def flag_gamma(L):
    r = len(L)-1
    chains = [None]
    for j in range(1,r+1):
        C = np.ones((len(L[j]),1<<(j-1)),dtype=np.int64)
        for i in range(1,j):
            # Each selected-rank chain extends to a maximal chain, of which
            # there are at most 15!/5! (ordered sequences of distinct labels).
            inc = csr_matrix((L[j][:,None] & L[i]) == L[i])
            C[:,1<<(i-1):1<<i] = inc @ chains[i]
        chains.append(C)
    beta = list(map(int,chains[-1][0]))
    for j in range(r-1):
        for m in range(1<<(r-1)):
            if m & (1<<j):
                beta[m] -= beta[m^(1<<j)]
    full = (1<<(r-1))-1
    return tuple(sum(beta[full^m] for m in range(1<<(r-2))
                     if not (m & (m<<1)) and m.bit_count()==i)
                 for i in range((r-1)//2+1))

x = sp.Symbol("x")
def sturm(c):
    f = sp.Poly.from_list(c[::-1],x,domain=sp.QQ)
    sf = f.sqf_part()
    seq = sf.sturm()
    def variations(s):
        s = [int(sp.sign(a)) for a in s if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (sf.degree(),variations([h.LC()*(-1)**h.degree() for h in seq]),
            variations([h.eval(0) for h in seq]),variations([h.LC() for h in seq]))

rows,stats,rankdiff = [],Counter(),Counter()
for A,mult in reps:
    tris = sorted(T)+[O[i] for i in A]
    n = len(tris)
    K = [ranks(tris,p) for p in (2,3)]
    assert [int(R[1023]) for R in K]==[9,10] and all(R[-1]==10 for R in K)
    changed = np.flatnonzero(K[0]!=K[1])
    types = Counter((int(s).bit_count(),int(K[0][s]),int(K[1][s])) for s in changed)
    rankdiff.update(types)
    pair = []
    for p,R in zip((2,3),K):
        L = flats(R)
        H,G = chow(L,n)
        assert flag_gamma(L)==G
        cert = sturm(H),sturm(G)
        stats[cert] += 1
        if cert != ((9,9,0,0),(4,4,0,0)):
            print("EXCEPTION",A,p,H,G,cert,flush=True)
        pair.append(G)
    g,h = pair
    delta = tuple(v-u for u,v in zip(g,h))
    rows.append((A,mult,len(changed),g,h,delta))
    print("A, multiplicity, differences in rank, G2, G3-G2:",
          A,mult,len(changed),g,delta,flush=True)

print("Sturm (square-free degree,V(-inf),V(0),V(+inf)) for H and G:",stats)
print("changed subset types (size,r2,r3):",rankdiff)
print("distinct G overall:",len({g for row in rows for g in row[3:5]}))
for k in (3,4,5):
    print("k, orbit multiplicity sum, changed-subset histogram (labelled):",k,
          sum(row[1] for row in rows if len(row[0])==k),
          {d:sum(row[1] for row in rows if len(row[0])==k and row[2]==d)
           for d in sorted({row[2] for row in rows if len(row[0])==k})})
P = [g for row in rows for g in row[3:5]]
print("minimum g0,g4:",min(g[0] for g in P),min(g[4] for g in P))
print("common dyadic cut, min/max of denominator^4 G(cut):")
for e in range(-12,5):
    t = -Fraction(2)**e
    a,b = t.as_integer_ratio()
    vals = [sum(c*a**i*b**(4-i) for i,c in enumerate(g)) for g in P]
    print(str(t),min(vals),max(vals))
```
