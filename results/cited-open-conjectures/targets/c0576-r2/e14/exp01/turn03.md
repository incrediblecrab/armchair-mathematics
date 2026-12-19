```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from tempfile import mkdtemp
import json
from scipy.optimize import linprog

E = 255
def sub(A,B):
    return (A & B) == A

def primal(S):
    span = {0}
    for i in range(1,8):
        if S & (1 << (i-1)):
            span |= {x^i for x in span}
    return min(3,len(span).bit_length()-1+int(bool(S&128)))

rk = [S.bit_count()-3+primal(E^S) for S in range(256)]
flats = [S for S in range(256) if all(rk[S | (1<<i)] > rk[S]
         for i in range(8) if not S & (1<<i))]
four = (15,29,108,158)
lines = [X for X in flats if rk[X] == 2 and not any(sub(X,H) for H in four)]
z = {G:8 if G==E else 5 if G in (*four,204) else
     3*sub(3,G)+2*sub(12,G) for G in flats}
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def rat(x):
    return F(float(x)).limit_denominator(100000)
def vec(xs):
    return list(map(rat,xs))

# Save nonnegative base witnesses once. They extend to arbitrary pencil
# coefficients: for U_X add its coefficient at the least bit of X\P
# if X is contained in B but not in P, and add nothing otherwise.
base_witness, exceptions = {}, {}
for P in flats:
    for B in flats:
        if P==B or not sub(P,B):
            continue
        bits = [1<<i for i in range(8) if (1<<i)&(B^P)]
        mid = [G for G in flats if P!=G!=B and sub(P,G) and sub(G,B)]
        rows = [[-int(bool(G&i)) for i in bits] for G in mid]
        rhs = [z[P]-z[G] for G in mid]
        sol = linprog([0]*len(bits),A_ub=rows or None,b_ub=rhs or None,
                      A_eq=[[1]*len(bits)],b_eq=[z[B]-z[P]],method="highs")
        if sol.status==2:
            exceptions[P,B] = (bits,mid,rows,rhs)
        else:
            assert sol.success
            x = vec(sol.x)
            assert min(x)>=0 and sum(x)==z[B]-z[P]
            assert all(dot(row,x)<=h for row,h in zip(rows,rhs))
            base_witness[f"{P},{B}"] = {str(i):str(v) for i,v in zip(bits,x) if v}
print("base witnesses",len(base_witness),"exceptional intervals",list(exceptions),flush=True)

# Leave point masses unrestricted in the dual calculation so every
# obstruction follows directly from the intermediate-flat constraints.
def project(P,B,X,Y,s):
    bits,mid,rows,rhs = exceptions[P,B]
    n = len(bits)
    h = lambda G: z[G]+s*sub(X,G)
    k = lambda G: int(sub(Y,G))-int(sub(Y,P))
    eq = [1]*n+[-k(B)]
    total = h(B)-h(P)
    A = [a+[k(G)] for a,G in zip(rows,mid)]+[[0]*n+[-1]]
    b = [h(P)-h(G) for G in mid]+[0]
    c = [0]*n+[1]
    free = (None,None)
    sol = linprog(c,A_ub=A,b_ub=b,A_eq=[eq],b_eq=[total],
                  bounds=free,method="highs")
    if sol.status==2:
        mat = [list(col)+[e] for col,e in zip(zip(*A),eq)]+[b+[total]]
        dest = [0]*(n+1)+[-1]
        alt = linprog([0]*(len(b)+1),A_eq=mat,b_eq=dest,
                      bounds=[(0,None)]*len(b)+[free],method="highs")
        assert alt.success
        u = vec(alt.x)
        assert min(u[:-1])>=0 and [dot(row,u) for row in mat]==dest
        return None,{},u
    assert sol.success
    u,mu = vec(sol.ineqlin.marginals),rat(sol.eqlin.marginals[0])
    t = rat(sol.fun)
    assert max(u)<=0 and dot(b,u)+mu*total==t
    assert [dot(col,u)+mu*e for col,e in zip(zip(*A),eq)]==c
    # Independently construct a nonnegative mass witness at the sharp bound.
    demand = [h(P)-h(G)-t*k(G) for G in mid]
    tot = total+t*k(B)
    pos = linprog([0]*n,A_ub=rows or None,b_ub=list(map(float,demand)) or None,
                  A_eq=[[1]*n],b_eq=[float(tot)],method="highs")
    assert pos.success
    x = vec(pos.x)
    assert min(x)>=0 and sum(x)==tot and all(dot(a,x)<=v for a,v in zip(rows,demand))
    return t,{str(i):str(v) for i,v in zip(bits,x) if v},u+[mu]

groups = defaultdict(list)
detail = {}
for X,Y in permutations(lines,2):
    bounds = []
    for s in (0,1,2):
        values = []
        for P,B in exceptions:
            t,x,u = project(P,B,X,Y,s)
            values.append(t)
            detail[f"{X},{Y},{s},{P},{B}"] = {
                "t":None if t is None else str(t),"mass_by_bit":x,
                "dual_nonzero":{str(g):str(v) for g,v in zip(
                    exceptions[P,B][1]+["t>=0","total"],u) if v}}
        bounds.append("empty" if None in values else str(max([F(0)]+values)))
    groups[tuple(bounds)].append((X,Y))
for bounds,pairs in groups.items():
    print("exact t lower endpoints for s=0,1,2:",bounds,
          "ordered pairs:",len(pairs),"examples:",pairs[:8])
print("named-pair class:",next(key for key,val in groups.items() if (33,66) in val))
print("mask 192 alone, endpoint:",
      next(key[0] for key,val in groups.items() if (33,192) in val))
out = Path(mkdtemp(prefix="fano_all_pencils_"))/"masses.json"
out.write_text(json.dumps({"base_witness":base_witness,"projections":detail,
    "pencil_extension":"For each interval P,B with X subset B but not P, add the pencil coefficient at the least bit of X minus P; otherwise add zero.",
    "endpoint_groups":{",".join(key):val for key,val in groups.items()}}))
print("compressed exact all-pair certificate:",out)
```
