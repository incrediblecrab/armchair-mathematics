```python
from collections import Counter
from math import comb
import numpy as np
import sympy as sp

# Independent control: a single binary vector matroid, with no parallel-
# connection or projected-chain formulas used to generate or count its flats.
# Bits 0..3 are ker(pi), bits 4..6 the plane, bits 7..8 the uniform line.
def direct(mark):
    C = [v for v in range(1,128) if v >> 4 in (0,1,2,4)]
    cols = C + [128,256,384,128 ^ mark]
    top = (1 << len(cols))-1
    sections = {sum(1 << i for i,c in enumerate(cols)
                    if (c & form).bit_count()%2 == 0)
                for form in range(1,512)}
    # Every subspace is an intersection of ambient linear hyperplanes.
    flats = {top}
    for sec in sorted(sections):
        flats.update({F & sec for F in flats})
    flats = list(flats)

    # Compress only after constructing the actual flats. Split V=K0+U;
    # B=<mark,128,256> lies in U. Acting on K0 by GL(K0), and shearing
    # U/B into K0, preserves every fiber and fixes the extra columns.
    # An orbit of W is specified by dim W, projection to U, and W cap B:
    # these determine dim(W cap K0) and the kernel of the lift map on
    # proj(W) cap B. GL acts transitively on injections with fixed kernel.
    low = 3 if mark == 8 else 4
    B = {v ^ w for v in (0,mark) for w in (0,128,256,384)}
    keys, ranks, reps, labels = {}, [], [], []
    def classify(F):
        W = {0}
        while F:
            bit = F & -F
            F ^= bit
            c = cols[bit.bit_length()-1]
            if c not in W:
                W.update([v ^ c for v in W])
        r = len(W).bit_length()-1
        return (r,tuple(sorted({v >> low for v in W})),tuple(sorted(W & B)))
    for F in flats:
        key = classify(F)
        g = keys.get(key)
        if g is None:
            g = keys[key] = len(reps)
            reps.append(F)
            ranks.append(key[0])
        labels.append(g)
    order = sorted(range(len(reps)),key=ranks.__getitem__)
    new = {g:i for i,g in enumerate(order)}
    labels = np.array([new[g] for g in labels],dtype=np.int32)
    reps, ranks = [reps[g] for g in order], [ranks[g] for g in order]
    assert reps[0] == 0 and reps[-1] == top and ranks[-1] == 9
    mask64 = (1<<64)-1
    lo = np.array([F & mask64 for F in flats],dtype=np.uint64)
    hi = np.array([F >> 64 for F in flats],dtype=np.uint64)
    def subcounts(F):
        select = ((lo & np.uint64(mask64^(F & mask64)))==0) & (
                  (hi & np.uint64(mask64^(F >> 64)))==0)
        counts = np.bincount(labels[select],minlength=len(reps))
        return {int(j):int(counts[j]) for j in np.flatnonzero(counts)}
    Z = [subcounts(F) for F in reps]
    assert sum(Z[-1].values()) == len(flats)
    # Check the orbit containment counts on a second actual flat, if any.
    last = {int(g):F for g,F in zip(labels,flats)}
    for g,F in last.items():
        if F != reps[g]:
            assert subcounts(F) == Z[g]

    # Matrices have UPPER flat on the row, LOWER flat on the column,
    # so convolution reverses matrix-factor order. Compute mu=Z^{-1};
    # then K_ij=(-1)^(r_i-r_j) sum_k Z_ik x^(r_k-r_j) mu_kj.
    mu,H = [],[]
    for i,sub in enumerate(Z):
        assert sub[i] == 1
        inv = Counter({i:1})
        for k,mult in sub.items():
            if k != i:
                for j,u in mu[k].items():
                    inv[j] -= mult*u
        mu.append({j:u for j,u in inv.items() if u})
        if i==0:
            H.append((1,))
            continue
        K = {j:[0]*(ranks[i]-ranks[j]+1) for j in sub}
        for k,mult in sub.items():
            for j,u in mu[k].items():
                K[j][ranks[k]-ranks[j]] += (-1)**(ranks[i]-ranks[j])*mult*u
        assert K.pop(i)==[1]
        h = [0]*ranks[i]
        for j,p in K.items():
            assert sum(p)==0
            c = 0
            for a,u in enumerate(p[:-1]):
                c -= u  # coefficient of x^a after division by x-1
                for b,v in enumerate(H[j]):
                    h[a+b] += c*v
        assert h == h[::-1]
        H.append(tuple(h))
    h = H[-1]
    gamma = []
    for i in range(5):
        gamma.append(h[i]-sum(c*comb(8-2*j,i-j) for j,c in enumerate(gamma)))
    return len(flats),len(reps),h,tuple(gamma)

base = (262144,20136960,170780988,238228952,29916900)
dm = (262144,14508800,103698608,129311482,14958450)
checks = {
    8: ((262144,18447872,147410276,196438804,23778324),
        (262144,17734400,135730260,174417252,20482236)),
    16: ((262144,18329600,145674428,193279132,23314140),
         (262144,17556992,133528764,170836632,19996020))
}
x = sp.symbols("x")
for mark,(dt,mix) in checks.items():
    n,c,h,g = direct(mark)
    assert g == tuple(map(sum,zip(base,dm,dt,mix)))
    poly = sp.Poly.from_list(h[::-1],x).sqf_part()
    st = poly.sturm()
    signs = lambda vals: [sp.sign(s) for s in vals if s]
    var = lambda v: sum(a!=b for a,b in zip(v,v[1:]))
    variations = tuple(var(signs(v)) for v in (
        [p.LC()*(-1)**p.degree() for p in st],
        [p.eval(0) for p in st], [p.LC() for p in st]))
    print("mark",mark,"actual flats",n,"orbit classes",c,"H* through center",h[:5],
          "gamma",g,"squarefree degree and Sturm variations",poly.degree(),variations,flush=True)
```
