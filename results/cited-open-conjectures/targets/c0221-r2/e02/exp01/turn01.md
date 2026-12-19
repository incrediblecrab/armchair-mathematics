```python
from functools import cache
from itertools import product
from math import gcd

P = 65537
chars = ((1,1), (1,-1), (-1,1), (-1,-1))

@cache
def comps(d):
    return tuple((i,j,k,d-i-j-k)
                 for i in range(d+1) for j in range(d-i+1)
                 for k in range(d-i-j+1))

@cache
def basis(a,b,e,f):
    # Lexicographic orbit representatives. A basis vector is the sum
    # over DISTINCT orbit points, signed by the character and with
    # coefficient +1 at its representative.
    out = []
    for x,y in product(comps(a), comps(b)):
        z = tuple(zip(x,y))
        if any((u+v)%2 != p for (u,v),p in zip(z,(0,0,1,1))):
            continue
        if z[0]>z[1] or z[2]>z[3]:
            continue
        if (e<0 and z[0]==z[1]) or (f<0 and z[2]==z[3]):
            continue
        out.append(z)
    return tuple(sorted(out))

def stack(a,b,e,f):
    src = basis(a,b,e,f)
    index = {z:i for i,z in enumerate(src)}
    rows = []
    cut = 0
    for s in (2,4,6,8):
        for h in range(max(0,s-b), min(s,a)+1):
            k = s-h
            for z in basis(a-h,b-k,e,f):
                # Coefficient at target representative z. Raise one
                # column to enumerate its preimages under lowering.
                row = {}
                for j,(u,v) in enumerate(z):
                    w = list(z)
                    w[j] = (u+h,v+k)
                    sign = 1
                    for i,c in ((0,e),(2,f)):
                        if w[i]>w[i+1]:
                            sign *= c
                            w[i],w[i+1] = w[i+1],w[i]
                    col = index.get(tuple(w))
                    if col is not None:
                        A,B = row.get(col,(0,0))
                        row[col] = (A+sign,B+sign*(u+v))
                rows.append(row)
        if s==4:
            cut = len(rows)
    return len(src),rows,cut

def rank_Q(rows):
    # Primitive integer echelon rows; every elimination is invertible
    # over Q and does not rely on a modular lower bound.
    piv = {}
    for row in rows:
        v = {j:A for j,(A,B) in row.items() if A}
        while v:
            i = min(v)
            w = piv.get(i)
            if w is None:
                piv[i] = v
                break
            c,d = v[i],w[i]
            g = gcd(c,d)
            c,d = c//g,d//g
            if d!=1:
                v = {j:d*t for j,t in v.items()}
            for j,t in w.items():
                t = v.get(j,0)-c*t
                if t:
                    v[j] = t
                else:
                    v.pop(j,None)
            g = gcd(*v.values())
            if g>1:
                v = {j:t//g for j,t in v.items()}
    return len(piv)

def mod_echelon(rows,q):
    piv = {}
    log = []
    for ri,row in enumerate(rows):
        v = {}
        for j,(A,B) in row.items():
            t = (A+q*B)%P
            if t:
                v[j] = t
        while v:
            i = min(v)
            c = v[i]
            w = piv.get(i)
            if w is None:
                inv = pow(c,-1,P)
                piv[i] = {j:t*inv%P for j,t in v.items()}
                log.append((ri,i,c))
                break
            for j,t in w.items():
                t = (v.get(j,0)-c*t)%P
                if t:
                    v[j] = t
                else:
                    v.pop(j,None)
    return log

def minor_det(rows,q,R,C):
    import numpy as np
    M = np.array([[(lambda t:(t[0]+q*t[1])%P)(rows[i].get(j,(0,0)))
                   for j in C] for i in R], dtype=np.int64)
    det = 1
    for k in range(len(C)):
        nz = np.flatnonzero(M[k:,k])
        if not len(nz):
            return 0
        i = k+int(nz[0])
        if i!=k:
            M[[k,i]] = M[[i,k]]
            det = -det
        t = int(M[k,k])
        det = det*t%P
        factors = M[k+1:,k]*pow(t,-1,P)%P
        M[k+1:,k:] = (M[k+1:,k:]-factors[:,None]*M[k,k:])%P
    return det

print("Character order ++,+-,-+,--; entries = (domain, classical rank, rank@1, rank@2); '-' means skipped", flush=True)
for degree in (8,10,12):
    for b in range(degree//2,0,-1):
        a = degree-b
        result = []
        for e,f in chars:
            n,rows,cut = stack(a,b,e,f)
            r = rank_Q(rows)
            ranks = []
            if r<n:
                for q in (1,2):
                    log = mod_echelon(rows[:cut],q)
                    ranks.append(len(log))
                    if len(log)>r:
                        L = log[:r+1]
                        R = [i for i,j,t in L]
                        C = [j for i,j,t in L]
                        det = minor_det(rows,q,R,C)
                        assert det != 0
                        print("CERT", (a,b),(e,f),"q",q,"r",r,
                              "zero-based rows",R,"columns",C,
                              "det mod 65537",det,flush=True)
            result.append((n,r,*ranks) if ranks else (n,r,'-','-'))
        print((a,b),result,flush=True)
```
