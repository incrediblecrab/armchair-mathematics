```python
import itertools as it
from collections import Counter
from math import prod
import numpy as np

def grid(q, r):
    return np.array(list(it.product(range(q), repeat=r)), dtype=np.int16)

def heights(x, t, n, p):
    return x.sum(axis=-1) + t, ((x-1) % n).sum(axis=-1) + (t-1) % p + 1

def exchange(h, g):
    return any(np.any(abs(a-b) == 1) for a in h for b in g)

def finish_nine():
    X, Y = grid(3,4), grid(9,4)
    A0 = X[[(551920 // 81**i) % 81 for i in (3,2,1,0)]]
    E = np.eye(4,dtype=np.int16)
    options = []
    for j in range(4):
        ok = []
        for v,c in it.product(X,range(3)):
            col = A0[j] + 3*v
            if not any(exchange(heights(3*X+b*E[j],0,9,3),
                                heights((3*(X@A0)+b*col)%9,b*c%3,9,3))
                       for b in (1,2)):
                ok.append((col,c))
        options.append(ok)
    assert list(map(len,options)) == [3,3,3,1]
    H = [heights(Y,t,9,3) for t in range(3)]
    hist, first = Counter(), None
    for cols in it.product(*options):
        A = np.array([a for a,c in cols])
        C = np.array([c for a,c in cols])
        Z, T = Y@A%9, Y@C%3
        if exchange(H[0],heights(Z,T,9,3)):
            hist[0] += 4*162
            continue
        for f,d in it.product(3*X,(1,2)):
            for t in (1,2):
                if exchange(H[t],heights((Z+t*f)%9,(T+t*d)%3,9,3)):
                    hist[t] += 4
                    break
            else:
                hist[3] += 4
                if first is None:
                    first = np.column_stack((np.vstack((A,f)),np.r_[C,d]))
    assert sum(hist.values()) == 108*162
    total = 1010880 * 243**4 * 162 * 24
    print("C9^4+C3: last 108*162 source-unordered cases;",
          "first successful short preimage t=0,1,2; no hit:",
          [hist[t] for t in range(4)], "total ordered automorphisms:", total,
          flush=True)
    if first is not None:
        mod = (9,9,9,9,3)
        dp = np.zeros((37,*mod),dtype=bool)
        dp[(0,)*6] = True
        for M in (np.eye(5,dtype=int),first):
            terms = [v for v,q in zip(M,mod) for _ in range(q-1)]
            for v in terms+[M.sum(axis=0)%mod]:
                dp[1:] |= np.roll(dp[:-1],tuple(v),axis=(1,2,3,4,5))
        print("candidate columns:",first.tolist(),
              "independent indexed DP, 36 reachable:",bool(dp[(36,0,0,0,0,0)]))
        assert not dp[(36,0,0,0,0,0)]
    return first is None

# Transfer a target from exponent m to pm by adding m times digit counts
# u and v on the long axes of U and V. If their total is r(p-1), the
# length increases by exactly r(pm-m). Their carry is u+vA in F_p^r.
# Reduction modulo m preserves the short coordinate and induces an
# automorphism (the short generator's long component reduces to zero).
def transfer_census(p,r):
    X = grid(p,r)
    Q = len(X)
    stride = p**np.arange(r-1,-1,-1)
    def enc(x):
        return (x%p) @ stride
    L = X.sum(axis=1)
    diff = ((X[:,None]-X[None,:])%p).sum(axis=-1)
    perms = list(it.permutations(range(r)))
    signs = [(-1)**sum(a[i]>a[j] for i in range(r) for j in range(i+1,r))
             for a in perms]
    pc = np.array([enc(X[:,a]) for a in perms])
    ids = it.combinations(range(1,Q),r)
    orbits, total = Counter(), 0
    while batch := list(it.islice(ids,2048)):
        C = np.array(batch)
        P = X[C]
        det = sum(s*np.prod(P[:,np.arange(r),a],axis=1,dtype=np.int32)
                  for a,s in zip(perms,signs))
        C = C[det%p != 0]
        if not len(C):
            continue
        total += len(C)
        Z = enc(X @ X[C])
        bad = C[~(L+diff[0,Z] == r*p).any(axis=1)]
        if len(bad):
            keys = np.sort(pc[:,bad],axis=-1) @ (Q**np.arange(r-1,-1,-1))
            orbits.update(map(int,keys.min(axis=0)))
    hist, residual = Counter(), []
    for k,w in orbits.items():
        A = X[[(k//Q**j)%Q for j in range(r-1,-1,-1)]]
        raw = X@A
        layers = L[None,:] + diff[:,enc(raw)]
        holes = int((~(layers == r*(p-1)).any(axis=1)).sum())
        hist[holes] += w
        if holes:
            residual.append((A,w,layers))
    print("p,r:",p,r,"mod-p source-unordered bases:",total,
          "uniform pure-long seed:",total-sum(orbits.values()),
          "among remainder, (#missing middle-digit carries, #bases):",
          sorted(hist.items()),"remaining orbits:",len(residual),flush=True)

    # For residue bases not handled by transfer, try a pure-long seed at
    # modulus p^2. For low V digits x, the low U digits are forced to be
    # w=(-xA mod p). For a lifted matrix A+pB, the high digits must have
    # syndrome -(w+xA)/p-xB and total rp-(|w|+|x|)/p.
    # This turns every x into a restriction on just the single vector xB.
    def pure_lift_count(A,layers):
        raw = X@A
        low = (-raw)%p
        base = L+low.sum(axis=1)
        carry = (low+raw)//p
        allow = np.ones((Q,Q),dtype=bool)
        for i in np.flatnonzero(base%p == 0):
            syn = enc(-carry[i]-X)
            allow[i] = ~(layers[syn] == r*p-base[i]//p).any(axis=1)
        for b in range(2,p):
            mul = enc(b*X)
            allow &= allow[mul[:,None],mul[None,:]]
        if not allow[0,0] or not allow.any(axis=1).all():
            return 0
        restricted = [i for i in range(1,Q) if not allow[i].all()]
        span, basis = {0:()}, []
        for i in sorted(restricted,key=lambda i: int(allow[i].sum())):
            if i not in span:
                span = {int(enc(X[j]+b*X[i])): u+(b,)
                        for j,u in span.items() for b in range(p)}
                basis.append(i)
        if not basis:
            return Q**r
        # Exact join on progressively larger spans; cap only genuinely
        # unresolved work, never treat a skipped case as a certificate.
        states = np.empty((1,0),dtype=np.int16)
        for j,i in enumerate(basis):
            vals = np.flatnonzero(allow[i])
            if len(states)*len(vals) > 400000:
                return None
            states = np.column_stack((np.repeat(states,len(vals),axis=0),
                                      np.tile(vals,len(states)))).astype(np.int16)
            checks = [v for v in restricted if span[v][j] and not any(span[v][j+1:])]
            for v in checks:
                coef = np.array(span[v][:j+1],dtype=np.int16)
                states = states[allow[v,enc(coef @ X[states])]]
                if not len(states):
                    return 0
        return len(states)*Q**(r-len(basis))

    resolved, positive, skipped, purebad = 0,0,0,0
    binary = []
    for A,w,layers in residual:
        nbad = pure_lift_count(A,layers)
        if nbad == 0:
            resolved += w
        elif nbad is None:
            skipped += w
        else:
            positive += w
            purebad += w*nbad
        if p == 2 and nbad != 0:
            binary.append((A,w))
    print("p,r:",p,r,"remaining mod-p bases with all lifts pure-seeded at p^2:",
          resolved,"with verified seedless lifts:",positive,
          "weighted number of such lifts:",purebad,"uncounted bases:",skipped,flush=True)

    if p == 2 and binary:
        B = grid(2,9).reshape(-1,3,3)
        for n in (4,8):
            Y = grid(n,3)
            left, nearfail = [],0
            for A,w in binary:
                mats = A+(n//2)*B
                for chunk in np.array_split(mats,8):
                    lens = Y.sum(axis=1)+((-Y @ chunk)%n).sum(axis=-1)
                    bad = ~(lens == 3*n).any(axis=1)
                    nearfail += w*int((bad & ~(lens == 3*n-1).any(axis=1)).sum())
                    left.extend((a,w) for a in chunk[bad])
            binary = left
            print("binary residual at modulus",n,"pure-seedless:",sum(w for a,w in left),
                  "also lacking length 3n-1:",nearfail,flush=True)
            if not left:
                break

if finish_nine():
    transfer_census(2,3)
    transfer_census(3,4)
```
