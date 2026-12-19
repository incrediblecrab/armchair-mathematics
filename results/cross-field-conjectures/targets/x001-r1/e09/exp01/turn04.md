```python
import itertools
from fractions import Fraction as F
from math import isqrt
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Test all k simultaneously on a dictionary containing two CHSH-tight
# quartets: axes on Alice and tilted directions on Bob, AND the reverse.
# A certificate is a distribution on four core signs per party. It must
# reproduce the core projection and dominate each optimized auxiliary
# length by the expected absolute sign difference, on BOTH parties.
def chsh(s, t):
    return s[0]*(t[2]+t[3]) + s[1]*(t[2]-t[3])

def reflect(s):
    return (s[0], -s[1], s[3], s[2])

sg = list(itertools.product((-1, 1), repeat=4))
pool = {(s,t) for s in sg for t in sg if chsh(s,t)==chsh(t,s)==2}
orbits = []
while pool:
    s,t = min(pool)
    orb = set()
    for u,v in ((s,t),(t,s),(reflect(s),reflect(t)),(reflect(t),reflect(s))):
        for e in (-1,1):
            orb.add((tuple(e*x for x in u),tuple(e*x for x in v)))
    assert orb <= pool
    pool -= orb
    orbits.append(sorted(orb))

def moment(f):
    return [F(sum(f(s,t) for s,t in orb),len(orb)) for orb in orbits]

def root_bounds(x):
    Q = 2**50
    v = x.numerator*Q*Q
    z = isqrt(v//x.denominator)
    return F(z,Q), F(z+(z*z*x.denominator!=v),Q)

def sym(q):
    return sp.Rational(q.numerator,q.denominator)

def recover(rows, rhs, ineq, caps, res):
    cols = [i for i in range(len(orbits)) if res.x[i]>1e-9] + [len(orbits)]
    delta = np.asarray(res.ineqlin.residual)
    tight = sorted(range(len(delta)), key=lambda i: abs(delta[i]))
    A = rows + [ineq[i] for i in tight]
    b = rhs + [caps[i] for i in tight]
    mat = sp.Matrix([[sym(row[i]) for i in cols] for row in A])
    piv = mat.T.rref()[1][:len(cols)]
    if len(piv)!=len(cols):
        return None
    sol = mat[list(piv),:].inv()*sp.Matrix([sym(b[i]) for i in piv])
    x = [F(0)]*(len(orbits)+1)
    for i,val in zip(cols,sol):
        x[i] = F(int(val.p),int(val.q))
    if min(x[:-1])<0 or any(sum(a*v for a,v in zip(row,x))!=b0 for row,b0 in zip(rows,rhs)):
        return None
    # Regardless of which approximate inequalities were active, take the
    # exact largest common slack for these exact feasible moment weights.
    x[-1] = min(cap-sum(a*v for a,v in zip(row[:-1],x)) for row,cap in zip(ineq,caps))
    return x

print("orbits (representative, size):",
      [(s[0],len(s)) for s in orbits], flush=True)
for a in map(F,("1/128","1/64","1/32","1/16","1/12","1/8","1/6","1/5",
                "1/4","3/10","1/3","3/8","2/5","7/17","12/29")):
    c,s = (1-a*a)/(1+a*a),2*a/(1+a*a)
    E = [(F(1),F(0)),(F(0),F(1)),(c,s),(c,-s)]
    Z = [[c*x*u+s*y*v for u,v in E] for x,y in E]
    rows = [[F(1)]*len(orbits)+[F(0)]]
    rhs = [F(1)]
    for i,j in itertools.product(range(4),repeat=2):
        rows.append(moment(lambda S,T: S[i]*T[j])+[F(0)])
        rhs.append(Z[i][j])
    ineq,caps = [],[]
    for i,j in itertools.combinations(range(4),2):
        for e in (1,-1):
            x,y = E[i]
            u,v = E[j]
            n2 = (c*(x-e*u))**2+(s*(y-e*v))**2
            m = moment(lambda S,T: e*S[i]*S[j])
            if (i,j) in ((0,1),(2,3)):
                # For a tight pair both inequalities are equalities.
                norm = F(isqrt(n2.numerator),isqrt(n2.denominator))
                assert norm*norm==n2
                rows.append(m+[F(0)])
                rhs.append(1-norm)
            else:
                ineq.append(m+[F(1)])
                caps.append(1-root_bounds(n2)[1])
    independent = sp.Matrix([[sym(z) for z in row] for row in rows]).T.rref()[1]
    af = lambda q: np.array(q,dtype=float)
    res = linprog([0]*len(orbits)+[-1], A_ub=af(ineq), b_ub=af(caps),
                  A_eq=af([rows[i] for i in independent]),
                  b_eq=af([rhs[i] for i in independent]),
                  bounds=[(0,None)]*len(orbits)+[(None,None)],method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-10,
                           "dual_feasibility_tolerance":1e-10})
    if not res.success:
        print("a",a,"LP status",res.message,flush=True)
        continue
    x = recover(rows,rhs,ineq,caps,res)
    if x is None:
        print("a",a,"exact reconstruction failed",flush=True)
        continue
    assert sum(x[:-1])==1
    # Independent replay on both sides, using squared rational comparisons.
    verified = True
    for side in range(2):
        for i,j,e in itertools.product(range(4),range(4),(-1,1)):
            length = sum(p*h for p,h in zip(x[:-1],
                moment(lambda S,T: abs((S,T)[side][i]-e*(S,T)[side][j]))))
            n2 = sum((w*(b-e*d))**2 for w,b,d in zip((c,s),E[i],E[j]))
            verified &= length*length >= n2
    print("a",str(a),"W",(str(c),str(s)),"both-side certificate",verified,
          "bridge slack lower",str(x[-1]),"nonzero orbits",sum(bool(v) for v in x[:-1]),
          flush=True)
    if a==F(1,3) or not verified:
        print("orbit masses",tuple(map(str,x[:-1])),flush=True)
```
