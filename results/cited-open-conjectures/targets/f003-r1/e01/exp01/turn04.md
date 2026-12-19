```python
from collections import Counter
from itertools import product
import numpy as np

def rref(A, p):
    A = np.asarray(A, dtype=np.int64).copy() % p
    piv = []
    for j in range(A.shape[1]):
        k = len(piv)
        nz = np.flatnonzero(A[k:, j])
        if not len(nz):
            continue
        i = k + nz[0]
        A[[k, i]] = A[[i, k]]
        A[k] = A[k] * pow(int(A[k, j]), -1, p) % p
        rows = np.flatnonzero(A[:, j])
        rows = rows[rows != k]
        A[rows] = (A[rows] - A[rows, j, None]*A[k]) % p
        piv.append(j)
    return A[:len(piv)], piv

def null(A, p):
    R, piv = rref(A, p)
    free = sorted(set(range(A.shape[1])) - set(piv))
    B = np.zeros((len(free), A.shape[1]), dtype=np.int64)
    B[:, free] = np.eye(len(free), dtype=np.int64)
    B[:, piv] = -R[:, free].T % p
    return B

# Independently generate all latin tables having a proper congruence,
# instead of assuming that the two Galkin tables exhaust each order.
# Base and fibers have prime orders q and r, hence affine coordinates.
# In (i,x)*(j,y)=(i*j,m_ij*x+d_ij(y)), latin rows force the slope
# to be independent of y. All internal fiber slopes are the same t
# since right translations give isomorphisms between fibers.
#
# g=S_(j,1) S_(j,0)^(-1) translates every fiber (the slopes cancel);
# on fiber j it shifts by 1-t != 0. Equivariance under g thus forces
# d_ij(y+1-t)-d_ij(y) to be constant. So d_ij(y)=b_ij*y+c_ij,
# with b_ij nonzero. We enumerate these coefficients below.
def census(q, r):
    ix = np.arange(q)
    I,J,K = np.indices((q,q,q)).reshape(3,-1)
    triples = np.arange(q**3)
    idx = lambda x,y: q*x+y
    v = q*q
    diag = np.eye(v, dtype=np.int64)[idx(ix,ix)]
    row0 = np.eye(v, dtype=np.int64)[ix]
    counts = Counter()
    slope_checks = 0
    nonmedial = []
    for a in range(2,q):
        Q = (a*ix[:,None] + (1-a)*ix[None,:]) % q
        H,L,V = Q[I,J], Q[I,K], Q[J,K]
        # Rescale each fiber to set m_(0,j)=t (0*j runs over the base).
        # In discrete logs of m_ij/t, self-distributivity gives the
        # following homogeneous linear equations modulo r-1.
        M = np.zeros((q**3,v), dtype=np.int64)
        for col, sign in ((idx(H,K),1),(idx(I,J),1),
                          (idx(L,V),-1),(idx(I,K),-1)):
            np.add.at(M,(triples,col),sign)
        M = np.vstack([M,diag,row0])
        for ell in (2,3,5):
            if (r-1) % ell == 0:
                assert len(rref(M,ell)[1]) == v, (q,r,a,ell)
                slope_checks += 1
        # Full rank mod every prime dividing r-1 gives zero kernel
        # mod r-1, including prime powers. Thus m_ij=t throughout.
        # The second slope b is invariant under diagonal inner action:
        # it depends only on the <a>-orbit of the difference i-j.
        orbits = []
        unseen = set(range(1,q))
        while unseen:
            x = min(unseen)
            orbit = []
            while x in unseen:
                orbit.append(x)
                unseen.remove(x)
                x = a*x % q
            orbits.append(orbit)
        for t in range(2,r):
            for vals in product(range(1,r), repeat=len(orbits)):
                db = np.zeros(q, dtype=np.int64)
                db[0] = (1-t) % r
                for orb, val in zip(orbits,vals):
                    db[orb] = val
                b = db[(ix[:,None]-ix[None,:]) % q]
                if np.any((b[H,K]-t*b[I,K]-b[L,V]*b[J,K]) % r):
                    continue
                counts["admissible slope systems"] += 1
                A = np.zeros((q**3,v), dtype=np.int64)
                for col, coef in ((idx(H,K),1),(idx(I,J),t),
                                  (idx(L,V),-1),(idx(I,K),-t),
                                  (idx(J,K),-b[L,V])):
                    np.add.at(A,(triples,col),coef)
                A = np.vstack([A,diag])
                space = null(A,r)
                # Changes of fiber origins: take a complement in the
                # affine-constant solution space to their coboundaries.
                E = np.eye(q, dtype=np.int64)
                gauge = (E[Q] - t*E[ix[:,None]] -
                         b[:,:,None]*E[ix[None,:]]).reshape(v,q).T
                assert not np.any((A @ gauge.T) % r)
                G = rref(gauge,r)[0]
                comp = []
                for z in space:
                    G1 = rref(np.vstack([G,z]),r)[0]
                    if len(G1) > len(G):
                        G = G1
                        comp.append(z.reshape(q,q))
                assert len(G) == len(space)
                counts["largest constant quotient dimension"] = max(
                    counts["largest constant quotient dimension"], len(comp))
                for coeff in product(range(r),repeat=len(comp)):
                    # Common rescaling of every fiber normalizes the
                    # first nonzero constant parameter to 1.
                    if next((x for x in coeff if x),1) != 1:
                        continue
                    c = sum((x*z for x,z in zip(coeff,comp)),
                            np.zeros((q,q), dtype=np.int64)) % r
                    i,x = np.divmod(np.arange(q*r)[:,None],r)
                    j,y = np.divmod(np.arange(q*r)[None,:],r)
                    T = r*Q[i,j]+(t*x+b[i,j]*y+c[i,j]) % r
                    n = len(T)
                    u = np.arange(n)
                    assert np.array_equal(T.diagonal(),u)
                    assert np.all(np.sort(T,axis=1)==u)
                    assert np.all(np.sort(T,axis=0)==u[:,None])
                    for s in T.T:
                        assert np.array_equal(s[T],T[np.ix_(s,s)])
                    left = T[T[:,:,None,None], T[None,None,:,:]]
                    failures = int(np.count_nonzero(left != left.swapaxes(1,2)))
                    counts["nonmedial" if failures else "medial"] += 1
                    if failures:
                        nonmedial.append((a,t,vals,coeff,failures))
    print("base,fiber", (q,r), "full-rank slope checks", slope_checks,
          "counts before identifying different projections", dict(counts),
          "nonmedial (base slope,fiber slope,b-orbits,constant,failures)",
          nonmedial, flush=True)

for p in (5,7,11):
    for q,r in ((3,p),(p,3)):
        census(q,r)
```
