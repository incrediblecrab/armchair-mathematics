```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from pysat.solvers import Solver

# Cover shapes globally, without fixing their orientation. Write B = h R H,
# H = [[1,a,b],[0,r,r*c],[0,0,s]]. Column signs allow a,c >= 0.
# KZ gives r^2+a^2 >= 1, s^2 >= r^2*(1-c^2), and ||Hm||_2 >= 1.
# A violator has s < 1 since e1 and the last dual column give product <= 3/s.
# Thus sqrt(3)/2 <= r <= 2/sqrt(3), 3/4 <= s < 1.
S = 32
L = tuple(m for m in product(range(-1,2), repeat=3) if m > (0,0,0))
N = len(L)
assert N == 13
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y,t): return tuple(a+t*b for a,b in zip(x,y))
def mult(m,l,h):
    return (m*l,m*h) if m>=0 else (m*h,m*l)
def mag(l,h): return max(-l,h)

same = [(i,j,add(m,n,1),add(m,n,-1)) for (i,m),(j,n) in combinations(enumerate(L),2)]
mixed = [(i,j,dot(m,n)) for i,m in enumerate(L) for j,n in enumerate(L)]
colors = tuple(range(8))
ham = tuple(tuple((a^b).bit_count() for b in colors) for a in colors)
def var(i,x): return 1+8*i+x
base = [[var(i,x) for x in colors] for i in range(2*N)]
base.append([var(L.index((1,0,0)),0)])  # ambient coordinate reflections
@lru_cache(None)
def forbidden(i,j,mask):
    return [(-var(i,x),-var(j,y)) for x in colors for y in colors
            if (mask>>ham[x][y]) & 1]

# If two spatial vectors v,w have dot k, product of Euclidean lengths g,
# and their chosen cube signs have dot d, then for every orthogonal R,
# (sign1.Rv)*(sign2.Rw) <= (3g+d*k+sqrt((9-d^2)*(g^2-k^2)))/2
# when the two factors are positive. Apply AM-GM to the sum after equalizing
# the Euclidean lengths, and resolve that sum along v+w and v-w.
GGRID=2**24
@lru_cache(None)
def cutoff(u,k,d):
    ell=2*u-d*k
    def excluded(i):
        g2=F(i,GGRID)
        if ell<0 or 9*g2>ell**2: return False
        return abs(d)==3 or 36*ell**2*g2 <= (ell**2+g2+8*k*k)**2
    lo=k*k*GGRID
    if not excluded(lo): return -1
    hi=1024*GGRID
    assert not excluded(hi)
    while hi-lo>1:
        mid=(lo+hi)//2
        if excluded(mid): lo=mid
        else: hi=mid
    return lo

def test_cell(a,b,c,r,s):
    A,B,C,R,T = a+4,b+4,c+4,r+1,s+1
    if R*R+A*A < S*S or T*T*S*S < r*r*(S*S-C*C):
        return None
    # Euclidean squared-length upper bounds are integers divided by dp^2,dq^2.
    # All occurrences of a,b,c,r,s in this function are scaled by S.
    dp,dq=S*S,S*r*s
    @lru_cache(None)
    def lengths(m):
        i,j,k=m
        al,ah=mult(j,a,A); bl,bh=mult(k,b,B); cl,ch=mult(k,c,C)
        x=S*mag(S*i+al+bl,S*i+ah+bh)
        y=R*mag(S*j+cl,S*j+ch)
        z=S*T*abs(k)
        p=x*x+y*y+z*z
        # H^-T m=(i,(j-a*i)/r,(k+c*(a*i-j)-b*i)/s).
        al,ah=mult(i,a,A); al-=S*j; ah-=S*j
        bl,bh=mult(i,b,B)
        lo=min(c*al,C*al); hi=max(c*ah,C*ah)
        x=dq*abs(i)
        y=S*s*mag(al,ah)
        z=r*mag(S*S*k+lo-S*bh,S*S*k+hi-S*bl)
        return p,x*x+y*y+z*z

    lens=[lengths(m) for m in L]
    if min(p for p,q in lens)<dp*dp: return None
    den=(dp*dq)**2
    def classify(u):
        z=u.numerator; d=u.denominator
        clauses=[]
        for i,j,k in mixed:
            gu=GGRID*lens[i][0]*lens[j][1]
            mask=sum(1<<h for h in range(4) if gu <= den*cutoff(u,k,3-2*h))
            if mask==15: return "single mixed pair"
            if mask: clauses.extend(forbidden(i,N+j,mask))

        # A product > u forces every primal length > u*s/sqrt(3) and
        # every dual length > u/sqrt(3), since ||H^-T e3||=1/s, ||H e1||=1.
        # For two vectors on the same side, the sum of their signed projections
        # is at most sqrt(3-h)*||v+w||_2 + sqrt(h)*||v-w||_2.
        for side in (0,1):
            tnum=4*z*z*(s*S if side==0 else dq)**2
            tden=3*d*d
            for i,j,plus,minus in same:
                pp=lengths(plus)[side]; mm=lengths(minus)[side]
                mask=0
                for h in range(4):
                    x=(3-h)*pp*tden; y=h*mm*tden
                    e=tnum-x-y
                    if e>=0 and 4*x*y<=e*e: mask|=1<<h
                if mask==15: return "single same-side pair"
                if mask: clauses.extend(forbidden(side*N+i,side*N+j,mask))

        # At-least-one clauses suffice: all other clauses forbid pairs.
        # UNSAT excludes every orientation; SAT is NOT an attained value.
        with Solver(name='g3',bootstrap_with=base) as sat:
            sat.append_formula(clauses)
            return "unresolved" if sat.solve() else "incompatible signs"
    return classify

targets=(F(3),F(25,8))
counts={u:Counter() for u in targets}
survivors={u:[] for u in targets}
total=0
for cell in product(range(0,16,4),range(-16,16,4),range(0,16,4),
                    range(27,37),range(24,32)):
    total+=1
    classify=test_cell(*cell)
    prev=None
    for u in targets:
        if classify is None:
            reason="KZ"
        elif prev not in (None,"unresolved"):
            reason="already excluded at 3"
        else:
            reason=classify(u)
        counts[u][reason]+=1
        if reason=="unresolved": survivors[u].append(cell)
        prev=reason

print("Shape cells",total,"coordinate order a,b,c,r,s; lower corners divided by 32")
print("Cell widths (4,4,4,1,1)/32; all rotation bounds exact")
for u in targets:
    print("Target product >",u,dict(counts[u]))
    print("Unresolved by (r,s) lower corner numerators:",sorted(Counter(
        (cell[3],cell[4]) for cell in survivors[u]).items()))
    print("First unresolved cells:",survivors[u][:5])
```
