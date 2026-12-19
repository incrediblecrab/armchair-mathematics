```python
from math import comb, gcd
from scipy.optimize import milp, Bounds, LinearConstraint
import numpy as np

def orbit_matrix(p):
    q = p*p
    n = q-1
    ds = [d for d in range(1,n+1) if n%d == 0]
    # Rows (sign,0) are nonidentity translations, (sign,1) have affine part 1.
    rows = [(s,d) for s in (0,1) for d in [1,0]+ds[1:]]
    cols, marks = [], []
    for r in range(3):
        w = p**r
        for h in ds:
            if r == 1 and (p-1)%h:
                continue
            # D over C_h: full preimage (*), trivial graph (+), parity graph (-).
            for kind in ['*','+']+(['-'] if h%2 == 0 else []):
                idx = (2*n)//(h*(2 if kind == '*' else 1))
                col = []
                for s,d in rows:
                    e = d or 1
                    contained = h%e == 0 and (kind == '*' or
                        s == ((h//e)%2 if kind == '-' else 0))
                    if not contained:
                        val = 0
                    elif d == 1:
                        val = idx*(q//w)
                    elif d == 0:
                        num = idx*(q//w)*(w-1)
                        assert num%n == 0
                        val = num//n
                    else:
                        val = idx
                    col.append(val)
                cols.append((r,h,kind))
                marks.append(col)
    return rows,cols,list(map(list,zip(*marks)))

def volume(p,m,rows):
    q = p*p
    result = []
    for s,k in rows:
        f,d,b = (0,p,p) if k == 0 else ((0,1,q) if k == 1 else (1,k,(q-1)//k))
        j = f+b-1
        result.append((2**j if d%2 else (4*m)**b) if s else
                      d**(1-f)*comb(2*j,j)*m**j)
    return result

def solve(A,b):
    # Floating-point search only; acceptance requires exact integer multiplication.
    a = np.array(A,dtype=float)
    res = milp(np.ones(a.shape[1]), integrality=np.ones(a.shape[1]),
               bounds=Bounds(0,np.inf), constraints=LinearConstraint(a,b,b),
               options={'time_limit':10,'mip_rel_gap':1.0})
    if res.x is None:
        return res.message
    x = list(map(lambda y:int(round(y)),res.x))
    if min(x)<0 or any(sum(u*v for u,v in zip(row,x))!=bi for row,bi in zip(A,b)):
        return 'unverified'
    return x

rows,cols,A = orbit_matrix(3)
print("rows",rows, "columns",len(cols))
vs = [volume(3,m,rows) for m in range(1,10)]
print("V(1)",vs[0])
# If all forward differences are permutation characters, Newton interpolation
# constructs a permutation representation for every positive integer m.
for k in range(9):
    b = vs[0]
    x = solve(A,b)
    print("difference",k,[(c,v) for c,v in zip(cols,x) if v] if isinstance(x,list) else x,flush=True)
    vs = [[v-u for u,v in zip(i,j)] for i,j in zip(vs,vs[1:])]
```
