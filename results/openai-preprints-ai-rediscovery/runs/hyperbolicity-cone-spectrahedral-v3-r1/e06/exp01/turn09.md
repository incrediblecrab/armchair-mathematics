```python
import itertools as it
import sympy as S

u = S.symbols("u")
data = [
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
A = [S.zeros(7) for _ in data]
for H, entries in zip(A, data):
    for i,j,b,m in entries:
        H[i,j] = H[j,i] = b + m*u
R = S.eye(7)[:,[0,1,3,6]]
R[:,2] = S.eye(7)[:,3] + S.eye(7)[:,5]
sym = list(it.combinations_with_replacement(range(3),2))

# At split 2 the forced vector in range coordinates is r. Write the
# update as r ∧ (q0,q1,q2,0), using r[3] != 0, and lift q_i q_j.
def row(y):
    L = sum((v*H for v,H in zip(y,A)), S.zeros(7))
    p = (y[0]*y[1])**2 + 4*sum(y)*sum(S.prod(t) for t in it.combinations(y,3))
    a = 4*(y[0]*y[1] + (y[0]+y[1])*y[3])
    samples, pts = [], []
    for t in it.count(8):
        M = L.subs(u,t)
        D = M.det(method="domain-ge")
        if not D:
            continue
        G = R.T*M.inv()*R
        r = S.Matrix([2*t-1,2*t-1,2*t-4,2*t])
        v = G*r
        H = D*((r.T*v)[0]*G - v*v.T)
        samples.append([p*(1 if i==j else 2)*H[i,j] for i,j in sym] + [D*a])
        pts.append(t)
        if len(pts)==8:
            break
    # Degree <= 7 by the complementary 5-minor formula, including r twice.
    V = S.Matrix([[t**j for j in range(8)] for t in pts])
    co = V.inv()*S.Matrix(samples)
    polys = list(S.Matrix([[u**j for j in range(8)]])*co)
    g = S.gcd_list(polys)
    return [S.cancel(v/g) for v in polys], S.Poly(g,u).monic()

ys = [(1,1,1,1),(1,2,1,1),(2,1,1,1),(1,1,2,1),(1,1,1,2),
      (1,2,3,4),(3,1,4,2),(2,3,1,4),(2,5,4,1),(4,3,2,1),
      (1,4,2,3),(3,2,5,4),(5,1,3,2)]
res = [row(y) for y in ys]
M = S.Matrix([v for v,g in res])
print("removed row factors:", {str(S.factor(g.as_expr())) for _,g in res})
r = M[:,:6].to_DM().rank()
print("generic coefficient, augmented ranks:", r, M.to_DM().rank())
for t in [1,2,3,5,7,11,17]:
    m = M.subs(u,t)
    cols = m[:,:6].rref()[1]
    if len(cols)==r and m.rank()==r+1:
        break
else:
    raise ValueError("No specialization witnessing generic inconsistency")
cols = list(cols)+[6]
rows = list(m[:,cols].T.rref()[1])
print("certificate seed columns, rows:", cols, rows)
g = None
for extra in [None]+[i for i in range(len(ys)) if i not in rows]:
    for j in ([0] if extra is None else range(len(rows))):
        I = rows[:]
        if extra is not None:
            I[j] = extra
        dm = M.extract(I,cols).to_DM()
        d = S.Poly(dm.domain.to_sympy(dm.det()),u)
        if not d.is_zero:
            g = d.monic() if g is None else g.gcd(d).monic()
    print("extra",extra,"augmented-minor gcd:",S.factor(g.as_expr()),flush=True)
    if g.degree()==0:
        break
```
