```python
from itertools import combinations
from fractions import Fraction as F
from math import gcd, lcm, isqrt, prod
from collections import Counter
import base64, zlib
from pysat.solvers import Solver
from pysat.card import CardEnc

raw=zlib.decompress(base64.b85decode("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G"))
rank0={tuple(raw[i:i+3]) for i in range(0,len(raw),3)}
assert len(rank0)==226
def sq(n): return n>=0 and isqrt(n)**2==n
def primitive(vals):
    v=sorted(map(F,vals))
    v=[x-v[0] for x in v]
    L=lcm(*(x.denominator for x in v))
    v=[int(x*L) for x in v]
    g=gcd(*v)
    v=tuple(x//g for x in v)
    return min(v,tuple(v[-1]-x for x in reversed(v)))
def places(shape):
    for v in {shape,tuple(shape[-1]-s for s in shape[::-1])}:
        for h in range(1,56//v[-1]+1):
            for j in range(57-h*v[-1]):
                yield tuple(j+h*s for s in v)

# Score every signed placement of the only nonconstant rank-zero slope.
# The globally cleared term is h*(h+sign*(i-anchor)), h a positive dilation.
scores=Counter()
for h in range(1,56//35+1):
    for j in range(57-35*h):
        for sign,anchor in ((1,j),(-1,j+35*h)):
            hits=tuple(i for i in range(57) if sq(h*(h+sign*(i-anchor))))
            scores[len(hits)]+=1
assert max(scores)<13
print("Exceptional quartet placement scores (zero included):",sorted(scores.items()))

# Reconstruct all reciprocal shapes justified by the explicit complete list
# for S. A pole away from a branch point must lie over a rational point
# for the untwisted sextic point list to transport.
S=(0,1,4,5,6,14)
finite=(F(16,3),F(2),F(7,2)) # branch-coordinate convention z=-x
sext={primitive((0,1,12,22,51,53))}
for pole in (None,)+finite:
    def mob(z):
        if pole is None: return z
        if z is None: return F(0)
        return None if z==pole else 1/(z-pole)
    A=tuple(mob(F(s)) for s in S)
    bad=True
    for z in finite+(None,):
        w=mob(z)
        if w is None: continue
        ratios=[(v-w)/(A[0]-w) for v in A]
        if all(sq(t.numerator) and sq(t.denominator) for t in ratios):
            bad=False
    shp=primitive(A)
    if bad and shp[-1]<=56: sext.add(shp)
print("Explicit sextuple shapes with complete exclusion:",sorted(sext))
assert primitive((0,6,13,15,16,18)) in sext

# Positive-rank certificates independent of a Selmer upper bound.
# If both [6]P and [8]P are nonzero at good reduction, P is nontorsion.
def infinite(b,c,d,x,y,den=1):
    p=1009
    A=(b*c+b*d+c*d)%p; B=b*c*d*(b+c+d)%p
    inv=pow(den,-1,p)
    P=(x*inv**2%p,y*inv**3%p)
    def add(S,T):
        if S is None: return T
        if T is None: return S
        x,y=S; u,v=T
        if x==u and (y+v)%p==0: return None
        m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        z=(m*m-A-x-u)%p
        return z,(m*(x-z)-y)%p
    D=add(P,P); H=add(D,D)
    return add(D,H) is not None and add(H,H) is not None

positive={}; unknown=set()
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        k=(b,c,d)
        if gcd(b,c,d)!=1 or (b,c)>(d-c,d-b) or k in rank0: continue
        if infinite(*k,0,b*c*d):
            positive[k]=(0,b*c*d,1)
            continue
        e=(-c*d,-b*d,-b*c)
        for den in (1,2,3):
            r,s,t=(i*den**2 for i in e)
            found=False
            for lo,hi in ((r+1,s),(t+1,20001)):
                for x in range(lo,hi):
                    n=(x-r)*(x-s)*(x-t)
                    if gcd(x,den)==1 and sq(n) and infinite(*k,x,isqrt(n),den):
                        positive[k]=(x,isqrt(n),den)
                        found=True
                        break
                if found: break
            if found: break
        else: unknown.add(k)
print("Primitive rank classes (certified zero, certified positive, unresolved):",len(rank0),len(positive),len(unknown))

def clauses(shapes):
    return {tuple(-1-i for i in v) for shape in shapes for v in places(shape)}
qcl=clauses({(0,)+k for k in rank0})
scl=clauses(sext)
extra=clauses({primitive((0,3,4,10,13)),primitive((0,1,3,8,46,51,53,54))})
ucl=clauses({(0,)+k for k in unknown})
print("Distinct placement clauses: quartet, sextuple, other supplied, search-only unresolved:",len(qcl),len(scl),len(extra),len(ucl))

# Short-window bounds prioritize robust surviving masks. Nothing is declared
# forbidden from a failure of the rank-positive witness search.
bounds=[]
for h in range(1,12):
    for j in range(57):
        for n in range(6,min(54,(56-j)//h+1)+1):
            cap=sum(sq(1+24*i) for i in range(n))
            v=tuple(j+h*i for i in range(n))
            bounds.append((sum(1<<i for i in v),cap,v))
base=CardEnc.equals(list(range(1,58)),bound=13,top_id=57)
for search_only in (True,False):
    with Solver(name='cadical195',bootstrap_with=base.clauses) as sol:
        sol.add_clause([1])
        for rows in (qcl,scl,extra,ucl if search_only else ()):
            for row in sorted(rows): sol.add_clause(row)
        top=base.nv
        for iteration in range(400):
            if not sol.solve():
                print("UNSAT for this pass; unresolved-shape avoidance =",search_only,flush=True)
                break
            v=tuple(x-1 for x in sol.get_model() if 1<=x<=57)
            m=sum(1<<i for i in v)
            violations=[(cap,inds) for mask,cap,inds in bounds if (mask&m).bit_count()>cap]
            if not violations or (not search_only and iteration==399):
                quads=Counter(primitive(t)[1:] for t in combinations(v,4))
                assert sum(quads.values())==715 and not rank0.intersection(quads)
                print("SURVIVOR",v,"short-bound violations",len(violations),
                      "unresolved quartet placements",sum(quads[k] for k in unknown))
                print("Non-basepoint positive-rank certificates (shape, Xnumer, Ynumer, den):",
                      [(k,*positive[k]) for k in sorted(quads) if k in positive and positive[k][0]!=0])
                break
            for cap,inds in violations:
                enc=CardEnc.atmost([i+1 for i in inds],bound=cap,top_id=top)
                top=enc.nv
                sol.append_formula(enc.clauses)
        else:
            print("Iteration limit for pass",search_only)
            continue
        if 'quads' in globals(): break
```
