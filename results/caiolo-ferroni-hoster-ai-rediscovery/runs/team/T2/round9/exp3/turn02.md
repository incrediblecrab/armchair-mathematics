```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
pairs = list(combinations(range(5), 2))
Cs = [(0,1,2), (0,1,3)]
edges = list(combinations(range(7), 2))
B = [(i,(i+1)%5,(i+3)%5) for i in range(5)]
cones = [(i,(i+1)%5,a) for a in (5,6) for i in range(5)]
N = 65536
masks = np.arange(N, dtype=np.int32)
bits = 1 << np.arange(16, dtype=np.int32)
size = np.array([s.bit_count() for s in range(N)], dtype=np.int8)

def reflection(C):
    a, = [a for a in range(5) if {(a-i-1)%5 for i in C} == set(C)]
    return lambda P: tuple(sorted((a-i)%5 for i in P))

def distance(P):
    return min((P[0]-P[1])%5, (P[1]-P[0])%5)

# Laplace expansion tables for every maximal minor of the quotient matrix.
minor_steps = []
pos = np.zeros(N, dtype=np.int32)
for k in range(1,13):
    J = np.array(list(combinations(range(16), k)), dtype=np.int8)
    bm = bits[J]
    sm = bm.sum(axis=1).astype(np.int32)
    minor_steps.append((J, pos[sm[:,None] ^ bm], (-1)**np.arange(k-1,-1,-1)))
    pos[sm] = np.arange(len(sm))
basis_masks = sm

def rank_table(C,I,J,p):
    faces = [B[i] for i in C] + [B[i] for i in range(5) if i not in C] + cones
    faces += [((i-1)%5,i,(i+1)%5) for i in I] + [(5,6,i) for i in J]
    M = np.zeros((21,19), dtype=np.int16)
    for j,f in enumerate(faces):
        a,b,c = sorted(f)
        for e,v in (((b,c),1),((a,c),-1),((a,b),1)):
            M[edges.index(e),j] = v
    M %= p
    h = 0
    for j in range(19):
        nonzero = np.flatnonzero(M[h:,j])
        if nonzero.size:
            t = h+nonzero[0]
            M[[t,h]] = M[[h,t]]
            row = M[h]*pow(int(M[h,j]),-1,p) % p
            M = (M - M[:,j,None]*row) % p
            M[h] = row
            h += 1
        if j==2:
            assert h==3
    assert h==15 and np.array_equal(M[:3,:3],np.eye(3)) and not M[3:,:3].any()
    Q = M[3:h,3:]
    det = np.ones(1, dtype=np.int16)
    for k,(cols,drop,sgn) in enumerate(minor_steps):
        det = ((det[drop]*Q[k,cols]*sgn).sum(axis=1)%p).astype(np.int16)
    ind = np.zeros(N, dtype=bool)
    ind[basis_masks[det!=0]] = True
    for b in bits:
        v = ind.reshape(-1,2*b)
        v[:,:b] |= v[:,b:]
    R = np.where(ind,size,np.int8(0))
    for b in bits:
        v = R.reshape(-1,2*b)
        np.maximum(v[:,b:],v[:,:b],out=v[:,b:])
    return R

def intervals(R):
    r = int(R[-1])
    cl = masks.copy()
    for b in bits:
        a, t = cl.reshape(-1,2*b), R.reshape(-1,2*b)
        a[:,:b] |= b*(t[:,b:] == t[:,:b])
    flats = masks[cl==masks]
    levels = [flats[R[flats]==k] for k in range(r+1)]
    assert levels[0].tolist()==[0] and levels[r].tolist()==[N-1]
    return cl, levels

def by_recursion(levels):
    # Propositions 4.6-4.7. Boolean zeta transforms sum F*(0,X)
    # over rank-j flats X contained in each higher flat.
    r = len(levels)-1
    F = np.zeros((N,r+1),dtype=np.int64)
    F[0,0] = 1
    H = [0]*(r+1)
    bounds = [1]+[0]*r
    for j,L in enumerate(levels):
        Y = F[L,:j+1]
        assert np.min(Y)>=0 and np.array_equal(Y,Y[:,::-1])
        total_bound = len(L)*int(np.max(Y))
        assert total_bound < 2**63
        for ell,v in enumerate(Y.sum(axis=0)):
            H[r-j+ell] += (-1)**(r-j)*int(v)
        if j==r:
            break
        T = np.zeros((N,j+1),dtype=np.int64)
        T[L] = Y
        for b in bits:
            v = T.reshape(-1,2*b,j+1)
            v[:,b:] += v[:,:b]
        for k in range(j+1,r+1):
            U = levels[k]
            gap = k-j
            bounds[k] += min(j+1,gap+1)*total_bound
            assert bounds[k] < 2**63
            term = T[U] if gap%2 else -T[U]
            # Convolution with 1+x+...+x^gap, via adjacent differences.
            d = np.zeros((len(U),k+2),dtype=np.int64)
            d[:,:j+1] = term
            d[:,gap+1:] -= term
            F[U,:k+1] += np.cumsum(d[:,:-1],axis=1)
    assert H[-1]==0 and H[:-1]==H[-2::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(H[i]-sum(c*comb(r-1-2*k,i-k) for k,c in enumerate(g)))
    return tuple(g),tuple(H[:-1])

def by_EL(cl,levels):
    r = len(levels)-1
    ix = np.zeros(N,dtype=np.int32)
    for L in levels:
        ix[L] = np.arange(len(L))
    D = np.zeros((16,len(levels[1]),1),dtype=np.int64)
    A = np.zeros_like(D)
    for j,b in enumerate(bits):
        if (cl[b] & -cl[b]) == b:
            D[j,ix[cl[b]],0] = 1
    for s in range(1,r):
        L = levels[s]
        w, nw = D.shape[2], 1+(s+1)//2
        nD = np.zeros((16,len(levels[s+1]),nw),dtype=np.int64)
        nA = np.zeros_like(nD)
        above = (D+A).sum(axis=0)
        below = np.zeros_like(above)
        for j,b in enumerate(bits):
            above -= D[j]+A[j]
            G = cl[L|b]
            ok = ((G^L)&(2*b-1)) == b
            dest = ix[G[ok]]
            np.add.at(nD[j,:,:w], dest, above[ok])
            if s+1<r:
                np.add.at(nA[j,:,1:], dest, below[ok,:nw-1])
            below += D[j]
        D,A = nD,nA
    return tuple(map(int,D.sum(axis=(0,1))[:1+(r-1)//2]))

data = {}
for C in Cs:
    refl = reflection(C)
    done = 0
    for I,J in product(pairs,repeat=2):
        image = (refl(I),refl(J))
        if (I,J)>image:
            continue
        for p in (2,3):
            R = rank_table(C,I,J,p)
            assert tuple(R[[127,3|(31<<7),4095]]) == ((6,6,10) if p==2 else (7,7,11))
            cl,levels = intervals(R)
            g,H = by_recursion(levels)
            assert g == by_EL(cl,levels)
            data[C,I,J,p] = data[C,*image,p] = (g,H)
        done += 1
        if done%13==0:
            print("verified",C,done,"orbit pairs",round(monotonic()-start,1),"sec",flush=True)
    assert done==52
assert len(data)==400

by_delta = defaultdict(Counter)
by_g = defaultdict(Counter)
by_fixed = defaultdict(set)
for C,I,J in product(Cs,pairs,pairs):
    g2,g3 = [data[C,I,J,p][0] for p in (2,3)]
    d = tuple(b-a for a,b in zip(g2,g3))
    by_delta[d][distance(J)] += 1
    by_g[g2,g3][C] += 1
    by_fixed[C,I,distance(J)].add((g2[0],g3[0]))
print("field differences -> labeled placement counts by pentagon distance of J")
for d,c in sorted(by_delta.items()):
    print(d,dict(c))
print("gamma2, gamma3[0], labeled multiplicities for the two contractions")
for (g2,g3),c in sorted(by_g.items()):
    print(g2,g3[0],tuple(c[C] for C in Cs))
print("classification by fixed C,I,distance(J); values are possible gamma0 pairs")
for C in Cs:
    buckets = defaultdict(list)
    for I in pairs:
        key = tuple(tuple(sorted(by_fixed[C,I,h])) for h in (1,2))
        buckets[key].append(I)
    print(C,dict(buckets))
z = sp.Symbol("z")
evidence = Counter()
for g,H in set(data.values()):
    P = sp.Poly.from_list(g[::-1],z,domain=sp.QQ)
    sq = P.sqf_part()
    seq = sq.sturm()
    def V(values):
        signs = [sp.sign(v) for v in values if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    minus = V([f.LC()*(-1)**f.degree() for f in seq])
    zero = V([f.TC() for f in seq])
    evidence[P.degree(),sq.degree(),minus,zero] += 1
    if minus-zero != sq.degree():
        print("candidate",next(k for k,v in data.items() if v==(g,H)),H,g,(sq.degree(),minus,zero))
print("distinct-polynomial Sturm census",dict(evidence))
print("sample H* F2 then F3",*[data[Cs[0],(0,1),(0,1),p][1] for p in (2,3)])
```
