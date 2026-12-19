```python
import sympy as sp

X,Y,Z,s,k = sp.symbols("X Y Z s k")
V = (X,Y,Z)
S = X+Y+Z
R = sp.Rational

# The last two products are Y,Z-symmetric. Their critical points coincide
# with Y=0 and X=0, respectively, so they also give targets for tree prefixes.
cases = [
    ("asymmetric reference", (X+Z)*(3*Y+Z), 0, 0),
    ("symmetric, Y=0", X*(Y+Z), 2, -1),
    ("symmetric, X=0", Y*Z*(6*X+5*Y+5*Z), R(2,3), -R(2,3)),
]

def variations(f):
    seq = f.sqf_part().sturm()
    def at(e):
        a = [sp.sign(g.LC())*e**g.degree() for g in seq]
        return sum(i != j for i,j in zip(a,a[1:]))
    return at(-1),at(1)

for name,Q,w,critical in cases:
    sub = {X:s+w, Y:s+1, Z:s-1}
    line = lambda f: sp.expand(f.subs(sub, simultaneous=True))
    q = line(Q)
    corr = line(sum(v*(S-v)*sp.diff(Q,v) for v in V))
    A = line(X*Y*Z)
    assert q.subs(s,critical) != 0 and q.diff(s).subs(s,critical) == A.subs(s,critical) == 0
    print(name, "w",w,"critical",critical,"Q there",q.subs(s,critical),
          "sum_i V_i(S-V_i)Q_i there",corr.subs(s,critical), flush=True)
    for p in (0,1):
        a = line(Y+Z+3*p*X)
        b = line(X*(Y+Z)+3*Y*Z if p==0 else 3*X*(Y+Z)+Y*Z)
        # Exact T_p(Q^k) on the pencil, with q^(k-2) stripped (k>=2).
        raw = sp.Poly(a*q**2 + k*q*(b*q.diff(s)+corr)
                      + 2*A*k*((k-1)*q.diff(s)**2+q*q.diff(s,2)), k)
        common = sp.gcd_list(raw.all_coeffs())
        f = sp.cancel(raw.as_expr()/common)
        f = sp.Poly(f,s,k,domain=sp.QQ).clear_denoms(convert=True)[1].primitive()[1].as_expr()
        F = sp.Poly(f,s)
        boundary = sp.Poly(sp.discriminant(f,s)*F.LC(),k).sqf_part()
        assert not boundary.is_zero
        boxes = [ab for ab,m in boundary.intervals(eps=R(1,16)) if ab[1]>=2]
        samples = {2}
        for lo,hi in boxes:
            samples.update(range(max(2,int(sp.floor(lo))-1),int(sp.ceiling(hi))+3))
        samples.add(max(samples)+1)
        prev = None
        firstbad = None
        transitions = []
        for n in sorted(samples):
            g = sp.Poly(f.subs(k,n),s,domain=sp.QQ).primitive()[1]
            sf = g.sqf_part()
            vm,vp = variations(g)
            missing = sf.degree()-(vm-vp)
            if missing != prev:
                transitions.append((n,missing))
                prev = missing
            if missing and firstbad is None:
                firstbad = (n,g.clear_denoms(convert=True)[1].all_coeffs(),sf.degree(),vm,vp)
        print(" parity",("even","odd")[p], "fixed factor",sp.factor(common),
              "critical k intervals",boxes, "integer transitions (k,nonreal distinct)",transitions,
              "first failure (k,residual,sqfree degree,V-,V+)",firstbad,flush=True)
```
