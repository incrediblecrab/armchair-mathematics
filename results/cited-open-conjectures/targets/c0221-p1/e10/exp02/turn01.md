```python
from collections import defaultdict
from functools import reduce
from itertools import combinations, product
from math import gcd, perm
from pathlib import Path
import pickle
import tempfile

work = Path(tempfile.mkdtemp(prefix="g34-brackets-"))
print("Private matrix cache:", work, flush=True)
p = 1009
r = (0, 1, 1, 2)
pairs = list(combinations(range(4), 2))

def matrix(B):
    cols, rows = [], {}
    for b0 in range(B + 1):
        for b1 in range(B - b0 + 1):
            for b2 in range(B - b0 - b1 + 1):
                b = (b0, b1, b2, B - b0 - b1 - b2)
                c = tuple(s + 3*v for s, v in zip(r, b))
                for i, j in pairs:
                    for k, l in pairs:
                        if i > k or j > l:
                            continue
                        t = tuple((i,j,k,l).count(h) for h in range(4))
                        x = tuple(u-v for u,v in zip(c,t))
                        if min(x) < 0:
                            continue
                        col = len(cols)
                        cols.append((b, (i,j), (k,l)))
                        terms = defaultdict(int)
                        for a,d,s in [(i,j,1), (j,i,-1)]:
                            for f,g,v in [(k,l,1), (l,k,-1)]:
                                y = tuple((a,f).count(h) for h in range(4))
                                z = tuple((d,g).count(h) for h in range(4))
                                terms[y,z] += s*v
                        # Use x^u/prod(u!) in both source and target;
                        # this exactly cancels the x falling factorial.
                        for (y,z), sign in terms.items():
                            if not sign:
                                continue
                            for h in range(4):
                                for order in range(3, c[h]+1, 3):
                                    for ey,ez in product(range(y[h]+1), range(z[h]+1)):
                                        ex = order-ey-ez
                                        if not 0 <= ex <= x[h]:
                                            continue
                                        e = (ex,ey,ez)
                                        out = tuple(u[:h]+(u[h]-v,)+u[h+1:]
                                                    for u,v in zip((x,y,z),e))
                                        row = rows.setdefault((e,)+out, {})
                                        a0,a1 = row.get(col,(0,0))
                                        w = sign*perm(y[h],ey)*perm(z[h],ez)
                                        row[col] = (a0+w, a1+w*(c[h]-order))
    rows = {k:{i:v for i,v in row.items() if v != (0,0)}
            for k,row in rows.items()}
    return cols, {k:row for k,row in rows.items() if row}

def primitive(a):
    g = reduce(gcd, a.values(), 0)
    return {i:v//g for i,v in a.items()} if g > 1 else a

def eliminate(rows, q, prime=None):
    piv, labels, det = {}, [], 1
    for label, src in sorted(rows.items(), key=lambda item:(len(item[1]), item[0])):
        a = {i:x+q*y for i,(x,y) in src.items()}
        if prime:
            a = {i:v%prime for i,v in a.items()}
        a = {i:v for i,v in a.items() if v}
        while a:
            j = min(a)
            if j not in piv:
                d = a[j]
                if prime:
                    det = det*d % prime
                    inv = pow(d,-1,prime)
                    a = {i:v*inv%prime for i,v in a.items()}
                else:
                    a = primitive(a)
                piv[j] = a
                labels.append((label,j))
                break
            u = piv[j]
            if prime:
                f = a[j]
                for i,v in u.items():
                    w = (a.get(i,0)-f*v)%prime
                    if w:
                        a[i] = w
                    else:
                        a.pop(i,None)
            else:
                g = gcd(a[j],u[j])
                s,f = u[j]//g, a[j]//g
                if s != 1:
                    a = {i:v*s for i,v in a.items()}
                for i,v in u.items():
                    w = a.get(i,0)-f*v
                    if w:
                        a[i] = w
                    else:
                        a.pop(i,None)
                if a:
                    a = primitive(a)
    return len(piv), labels, det

for B in (3,4,5):
    cols, rows = matrix(B)
    with (work/f"B{B}.pkl").open("wb") as fp:
        pickle.dump((cols,rows),fp)
    R,_,_ = eliminate(rows,0)
    print("B, rows, columns, rank_Q(0), classical nullity:",
          B,len(rows),len(cols),R,len(cols)-R,flush=True)
    for q in (0,2):
        rank,labels,det = eliminate(rows,q,p)
        print("  q, rank mod 1009, pivot minor determinant:",q,rank,det,flush=True)
        if q == 2 and rank > R:
            chosen = labels[:R+1]
            rr = [k for k,j in chosen]
            cc = [j for k,j in chosen]
            from sympy.polys.domains import GF
            from sympy.polys.matrices import DomainMatrix
            F = GF(p)
            indices = {j:i for i,j in enumerate(cc)}
            minor = {i:{indices[j]:F(x+2*y) for j,(x,y) in rows[k].items() if j in indices}
                     for i,k in enumerate(rr)}
            d = int(DomainMatrix(minor,(R+1,R+1),F).det())%p
            assert d
            print("COUNTEREXAMPLE:",B,"minor size",R+1,"det",d,
                  "first accepted rows/columns under the specified ordering",flush=True)
```
