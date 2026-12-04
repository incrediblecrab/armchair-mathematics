```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

E = [1]
for _ in range(14):
    a = E[-1] << 1
    E.append(a ^ (0x13 if a & 16 else 0))
L = {v:i for i,v in enumerate(E)}
M = np.array([[E[(L[a]+L[b])%15] if a and b else 0 for b in range(16)]
              for a in range(16)], dtype=np.uint8)
inv = np.array([0]+[E[-L[v]%15] for v in range(1,16)], dtype=np.uint8)
sq = M.diagonal()
cube = M[sq,np.arange(16)]
seconds = {min(E[(i+3*j)%15] for j in range(5)) for i in range(3)}

# A Frobenius-stable free orbit need not consist of rational points.
# For D=t^s, u^5=D gives u^16/u=zeta^s. With first nonzero
# coordinate k, write x_i=u^((i-k) mod 5) p_i, all p_i in F16.
counts = np.zeros((15,)*4, dtype=int)
records = []
for k in range(4):
    pts = []
    for tail in product(range(16), repeat=4-k):
        if next((v for v in tail if v),0) in seconds:
            pts.append((0,)*k + (1,) + tail)
    P = np.array(pts, dtype=np.uint8)
    e = [(i-k)%5 for i in range(5)]
    for s in range(5):
        fac = [E[s*n%15] for n in range(4)]
        requirements = []
        valid = np.ones(len(P), dtype=bool)
        for w in range(1,5):
            j = 2*w%5
            out = np.zeros(len(P), dtype=np.uint8)
            for i in range(5):
                if i == j:
                    continue
                l = (w-2*i)%5
                out ^= M[fac[(2*e[i]+e[l])//5], M[sq[P[:,i]], P[:,l]]]
            coeff = M[fac[3*e[j]//5], cube[P[:,j]]]
            req = M[out,inv[coeff]]
            valid &= ((out == 0) == (coeff == 0))
            requirements.append(req)
        reqs = np.array(requirements).T
        for i in np.flatnonzero(valid):
            req = tuple(map(int, reqs[i]))
            idx = tuple(v-1 if v else slice(None) for v in req)
            counts[idx] += 1
            records.append((req, k, s, pts[i]))

hist = Counter(map(int,counts.ravel()))
print("F16-stable free orbits per parameter:",sorted(hist.items()))
for n in sorted(hist,reverse=True)[:5]:
    print(n, "first such parameters:", (1+np.argwhere(counts==n)[:12]).tolist())
print("At lambda=(1,1,1,1), by twist:", sorted(Counter(s for req,k,s,p in records
      if all(v in (0,1) for v in req)).items()))

def ranks(A):
    A = A.copy()
    n,nr,nc = A.shape
    r = np.zeros(n,dtype=int)
    rows = np.arange(nr)
    for c in range(nc):
        nz = (A[:,:,c] != 0) & (rows >= r[:,None])
        ids = np.flatnonzero(nz.any(axis=1))
        if not len(ids):
            continue
        i = r[ids]
        j = nz[ids].argmax(axis=1)
        A[ids,i],A[ids,j] = A[ids,j].copy(),A[ids,i].copy()
        piv = M[inv[A[ids,i,c]][:,None], A[ids,i,:]]
        coeff = A[ids,:,c].copy()
        coeff[rows <= i[:,None]] = 0
        A[ids] ^= M[coeff[:,:,None],piv[:,None,:]]
        r[ids] += 1
    return r

choices = np.array(list(combinations(range(16),7)))
mons = list(combinations_with_replacement(range(5),4))
good = []
for pars in 1+np.argwhere(counts==16):
    lam = tuple(map(int,pars))
    reps = [(k,s,p) for req,k,s,p in records if all(not a or a==b for a,b in zip(req,lam))]
    assert len(reps)==16
    jac = []
    blocks = [[] for _ in range(5)]
    for k,s,p in reps:
        e = [(i-k)%5 for i in range(5)]
        J = []
        for w in range(1,5):
            row = [0]*5
            for i in range(5):
                l = (w-2*i)%5
                a = lam[w-1] if i==l else 1
                row[l] ^= int(M[a,M[E[(s*((2*e[i]+e[l])//5))%15],sq[p[i]]]])
            J.append(row[:k]+row[k+1:])
        jac.append(J)
        for w in range(5):
            values = []
            for mon in mons:
                if sum(mon)%5!=w:
                    continue
                a = E[(s*(sum(e[i] for i in mon)//5))%15]
                for i in mon:
                    a = M[a,p[i]]
                values.append(a)
            blocks[w].append(values)
    jr = ranks(np.array(jac,dtype=np.uint8))
    # The Jacobian at the fixed point in chart x0=1 is the identity.
    if min(jr)<4:
        print("not transverse:",lam,Counter(map(int,jr)))
        continue
    B = [np.array(b,dtype=np.uint8) for b in blocks]
    R = np.concatenate([np.column_stack([ranks(b[c]) for b in B])
                        for c in np.array_split(choices,24)])
    H = R.sum(axis=1)
    i = int(H.argmin())
    good.append(lam)
    print("host",lam,"twists",dict(Counter(s for k,s,p in reps)),
          "quartic rank histogram",sorted(Counter(map(int,H)).items()),
          "best ranks",R[i].tolist())
    if H[i]<=30:
        print("HIT: (chart k, twist s, rational vector p):", [reps[j] for j in choices[i]])
print("transverse hosts with 16 stable orbits:",len(good))
```
