```python
from math import gcd, lcm, prod
from fractions import Fraction
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form as hnf, smith_normal_form as snf

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.QQ)
def char(M):
    return P(M.charpoly(x).as_expr())

I = s.eye(6)
A = 2*I
for i,j in [(1,3),(3,4),(4,5),(5,6),(2,4)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
alpha = [tuple(A[:,i]) for i in range(6)]
S = [I-A[:,i]*I[i,:] for i in range(6)]

def orbit(v):
    seen,todo = {v},[v]
    for u in todo:
        for i,r in enumerate(alpha):
            z = tuple(a-u[i]*b for a,b in zip(u,r))
            if z not in seen:
                seen.add(z)
                todo.append(z)
    return sorted(seen)

V = orbit((1,0,0,0,0,0))
R = [r for r in orbit(alpha[0]) if r > (0,)*6]
vi = {v:i for i,v in enumerate(V)}
ri = {r:i for i,r in enumerate(R)}
edges = [[(i,vi[z]) for i,v in enumerate(V)
          if (z:=tuple(a+b for a,b in zip(v,r))) in vi] for r in R]
assert len(V)==27 and len(R)==36 and all(len(e)==6 for e in edges)

# The remaining Weyl classes have a fixed weight for every q.
reps = [
    ("6531",108,36), ("64321",10,60), ("65321",36,108),
    ("65431",12,60), ("654321",12,90), ("64524321",9,72),
    ("564543241321",72,54), ("65432454324321",36,180),
    ("654324565413245413241321",648,270),
]
rows = []
for word,c,control in reps:
    w = I
    for ch in word:
        w = w*S[int(ch)-1]
    d = char(w)
    p = [vi[tuple(w*s.Matrix(v))] for v in V]
    perm = []
    for r in R:
        z = tuple(w*s.Matrix(r))
        perm.append(ri[max(z,tuple(-a for a in z))])
    cycles,seen = [],set()
    for j in range(len(R)):
        if j in seen:
            continue
        cyc = []
        while j not in seen:
            seen.add(j)
            cyc.append(j)
            j = perm[j]
        cycles.append(cyc)

    lattices = {s.ImmutableMatrix(s.zeros(6,0)):0}
    for k,cyc in enumerate(cycles):
        J = hnf(s.Matrix.hstack(*(s.Matrix(R[j]) for j in cyc)))
        nxt = lattices.copy()
        for L,m in lattices.items():
            K = s.ImmutableMatrix(hnf(L.row_join(J)))
            nxt[K] = nxt.get(K,0) | m | (1<<k)
        lattices = nxt
    data = sorted(((m,L) for L,m in lattices.items()),key=lambda z:z[0].bit_count())
    coefs,terms = [],[]
    for j,(m,L) in enumerate(data):
        par = list(range(27))
        def find(a):
            while a != par[a]:
                par[a] = par[par[a]]
                a = par[a]
            return a
        for k,cyc in enumerate(cycles):
            if m & (1<<k):
                for h in cyc:
                    for a,b in edges[h]:
                        par[find(a)] = find(b)
        flag = int(all(find(i)!=find(p[i]) for i in range(27)))
        coeff = flag-sum(coefs[i] for i in range(j) if data[i][0]&m == data[i][0])
        coefs.append(coeff)
        if not coeff:
            continue

        # On X/L, the index of q-w is its free determinant times
        # the kernel size on torsion. The latter is periodic modulo
        # the torsion exponent; no polynomial interpolation is needed.
        if L.cols:
            piv = list(L.T.rref()[1])
            action = L[piv,:].inv()*(w*L)[piv,:]
            assert L*action == w*L
            free = d.exquo(char(action))
            smith = snf(L,domain=s.ZZ)
            e = lcm(*(abs(int(smith[i,i])) for i in range(L.cols)))
        else:
            free,e = d,1
        torsion = []
        for r in range(e):
            q0 = 2+(r-2)%e
            H = hnf((q0*I-w).row_join(L))
            index = prod(int(H[i,i]) for i in range(6))
            t,rem = divmod(index,int(free.eval(q0)))
            assert not rem and t >= 1
            torsion.append(t)
        terms.append((coeff,free,torsion))

    period = lcm(*(len(t) for _,_,t in terms))
    ns = [sum((a*t[r%len(t)]*f for a,f,t in terms),P(0)) for r in range(period)]
    period = next(e for e in range(1,period+1) if period%e==0 and
                  all(u==ns[i%e] for i,u in enumerate(ns)))
    ns = ns[:period]
    assert ns[2%period].eval(2)==control
    rows.append((c,d,ns))
    print("word",word,"torus",s.factor(d.as_expr()),"period",period,
          "N_w by residue:",[str(s.factor(n.as_expr())) for n in ns],
          "torus minus N_w:",[str(s.factor((d-n).as_expr())) for n in ns])

M = lcm(*(len(ns) for _,_,ns in rows))
B = P(1)
for _,d,_ in rows:
    B = B.lcm(d)
nums = [sum((ns[r%len(ns)]*B.exquo(d)*s.Rational(1,c) for c,d,ns in rows),P(0))
        for r in range(M)]
assert nums[2%M].eval(2)/B.eval(2) == s.Rational(109708076,272449359)
assert nums[3%M].eval(3)/B.eval(3) == s.Rational(305800895255,719830504393)
print("common period",M,"denominator",s.factor(B.as_expr()))
print("limits by residue",[n.LC()/B.LC() if n.degree()==B.degree() else 0 for n in nums])

# Certify strict increase beyond the finite scan, not just convergence.
# B(x)>0 at x>1 because it is a monic product of cyclotomic factors.
for r in range(M):
    gap = nums[(r+1)%M].shift(1)*B - nums[r]*B.shift(1)
    first = 2+(r-2)%M
    for start in range(first,513,M):
        co = gap.shift(start).all_coeffs()
        if min(co)>=0 and co[-1]>0:
            exceptions = [(q,gap.eval(q)) for q in range(first,start,M)
                          if gap.eval(q)<=0]
            print("residue",r,"gap degree",gap.degree(),"positive-coefficient shift",start,
                  "least shifted coefficient",min(co),"earlier nonpositive gaps",exceptions)
            break
    else:
        print("residue",r,"no coefficient sign certificate")
```
