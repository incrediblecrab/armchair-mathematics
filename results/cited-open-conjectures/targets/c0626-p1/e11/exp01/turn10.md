```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix, Rational

# A global test for the tagged projection, including the high-direction
# cases. Use character orthogonality on exactly the forbidden indexed
# layers of B, with separate variables for characters that kill the
# marked line and those that do not. This needs no prefix size cutoff.
#
# For the three spectra with a triple, delete one zero triple first.
# The resulting zero-total A has length 27. It cannot have a 6-zero
# (disjoint 3+6 forces 15), a 12-zero (adjoin the triple), a 15-zero,
# or a 3-zero (two disjoint triples force 15). Complementation thus
# leaves only lengths 0,9,18,27 among its augmented zeros. A has either
# six doubled points and fifteen singles or five doubles and seventeen
# singles. Mark two simple points of A which were simple in T.
#
# In the no-triple case take A=T and mark two of its sixteen singles.
# The complete distribution in each normal direction is (a,b,c).
# In both cases total zero and length divisible by 3 imply a=b=c mod 3.
# Use an oriented character for each of the 728 nonzero horizontal
# characters and each of the 1458 transverse characters (the latter
# evaluated after orienting so that the + mark projects to +1). The
# variables below identify conjugate types but count *oriented* chars.
def binom(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def layers(a,b,c):
    # Return twice the real part of each coefficient; exact Eisenstein
    # ring via three integer lanes before taking the field trace.
    p=[[1,0,0]]
    for t,m in enumerate((a,b,c)):
        for _ in range(m):
            p.append([0,0,0])
            for j in range(len(p)-1,0,-1):
                for v in range(3):
                    p[j][(v+t)%3]+=p[j-1][v]
    return tuple(2*x-y-z for x,y,z in p)

def system(n,doubles,R,nd,ns,neq):
    # nd,ns count projected opposite and equal direction-pairs, weighted
    # by the product of their physical multiplicities. neq counts pairs
    # of identical indexed terms in B. All other index pairs in B have
    # linearly independent nonzero projections.
    size=n-2
    assert neq==doubles
    types=[]
    for mode in (0,1):
        for a in range(n+1):
            for b in range(n-a+1):
                c=n-a-b
                if b>c or (a-b)%3 or (b-c)%3: continue
                aa,bb,cc=(a-2,b,c) if mode==0 else (a,b-1,c-1)
                if min(aa,bb,cc)<0: continue
                types.append((mode,aa,bb,cc))
    rows=[]; rhs=[]; labels=[]
    def row(f,y,name):
        vals=[int(f(*p)) for p in types]
        common=abs(int(y))
        for x in vals: common=gcd(common,abs(x))
        if not common: return
        rows.append([x//common for x in vals]); rhs.append(int(y)//common)
        labels.append(name)
    for mode,N in ((0,728),(1,1458)):
        row(lambda m,a,b,c: int(m==mode),N,("chars",mode))
        # For a nonvertical term, horizontal a-marginal is 242/728;
        # transverse a-marginal is 1/3.
        row(lambda m,a,b,c: a if m==mode else 0,
            size*(242 if not mode else 486),("zero-class",mode))
        indep=comb(size,2)-neq-nd-ns
        # Horizontal: 80 nonzero functionals kill two independent
        # projections; 242 kill a single direction. Transverse: 162 and
        # 486 respectively. A same-projection pair has distinct tags,
        # hence cannot have both evaluations zero transversely.
        y=(80*indep+242*(nd+ns+neq) if not mode
           else 162*indep+486*(nd+neq))
        row(lambda m,a,b,c: comb(a,2) if m==mode else 0,y,("00",mode))
        # Opposite-direction pairs have opposite total evaluations for
        # transverse characters by the cap condition. Same-direction
        # pairs there have evaluations differing by a nonzero constant.
        # Count agreements for arbitrary (not necessarily zero) classes.
        y=(242*indep+728*(ns+neq)+242*nd if not mode
           else 486*(indep+nd)+1458*neq)
        row(lambda m,a,b,c: sum(comb(k,2) for k in (a,b,c)) if m==mode else 0,
            y,("equal",mode))
    # Total same-class triples: three distinct cap points are affinely
    # independent. Two equal points + one other impose one equation.
    repeated=neq*(size-2)
    y=(comb(size,3)-repeated)*242+repeated*728
    row(lambda m,a,b,c: sum(comb(k,3) for k in (a,b,c)),y,"mono3")
    forbidden={3,15,27} if n==30 else {3,6,12,15,21,24}
    for l in range(size+1):
        f0=(l in forbidden or l+2 in forbidden)
        f1=l+1 in forbidden
        if f0:
            row(lambda m,a,b,c: layers(a,b,c)[l],-2*comb(size,l),("B zero",l))
        if f1:
            # Twice the sum of character traces at targets +/- e7,
            # with a harmless common factor removed.
            row(lambda m,a,b,c: (2 if not m else -1)*layers(a,b,c)[l],
                -4*comb(size,l),("B +/-",l))
    # N1(B)=0 since neither mark has another occurrence and a third
    # point on the marked line is impossible. No zero pair except the
    # nd opposite-direction pairs counted with multiplicity.
    row(lambda m,a,b,c: layers(a,b,c)[1],-2*size,"N1")
    row(lambda m,a,b,c: layers(a,b,c)[2],4374*nd-2*comb(size,2),"N2")
    return types,rows,rhs,labels

def rational_feasible(A,b,x):
    inds=np.flatnonzero(x>1e-8).tolist()
    M=Matrix([[r[i] for i in inds] for r in A]); B=Matrix(b)
    piv=list(M.T.rref()[1])
    if len(piv)!=len(inds): return False,None
    v=M[piv,:].inv()*B[piv,:]
    if min(v)<0 or M*v!=B: return False,None
    return True,(inds,v)

def check(n,d,R,nd,ns,show=False):
    types,A,b,labels=system(n,d,R,nd,ns,d)
    arr=np.array(A,float); rhs=np.array(b,float)
    scale=np.maximum(1,np.maximum(np.max(abs(arr),axis=1),abs(rhs)))
    mat=arr/scale[:,None]; y=rhs/scale
    # Minimize the number of characters whose least occupied affine
    # hyperplane in A has <=2 terms. These include either projected
    # hyperplanes or sheared last-coordinate tag classes.
    obj=np.array([min(a+2*(m==0),b+(m==1),c+(m==1))<=2
                  for m,a,b,c in types],float)
    res=linprog(obj,A_eq=mat,b_eq=y,bounds=(0,None),method="highs")
    if res.success:
        ok,sol=rational_feasible(A,b,res.x)
        assert ok,("uncertified primal",res.message)
        ii,v=sol
        val=sum(t for j,t in zip(ii,v) if obj[j])
        # Exact weak-duality lower bound: round the candidate multiplier
        # to a common denominator, then absorb all reduced-cost errors
        # using total mass 2186. This is valid even for degenerate bases.
        den=10**14
        mult=[round(float(t)*den) for t in (res.eqlin.marginals/scale)]
        deficit=max([0]+[sum(z*r[j] for z,r in zip(mult,A))-int(obj[j])*den
                          for j in range(len(types))])
        lb=Rational(sum(z*t for z,t in zip(mult,b))-2186*deficit,den)
        assert lb<=val
        ceil_even=2*((int(lb.p)+2*int(lb.q)-1)//(2*int(lb.q)))
        return ("relaxation feasible",str(val),ceil_even)
    # Construct and check an exact Farkas certificate, not a floating
    # solver status. A multiplier perturbation is covered by total mass.
    nr=len(b)
    dual=linprog(y,A_ub=-mat.T,b_ub=np.zeros(len(types)),
                 bounds=[(-1,1)]*nr,method="highs")
    assert dual.success
    den=10**14
    w=[round(float(z)*den) for z in dual.x/scale]
    mn=min(sum(z*r[j] for z,r in zip(w,A)) for j in range(len(types)))
    target=sum(z*t for z,t in zip(w,b))
    assert target<2186*mn,("unverified infeasibility",res.message,dual.fun)
    return ("exact exclusion",target-2186*mn,den)

# Evaluate all local shapes with simple marks. Shapes with larger R are
# not assumed more random: the two second moments use their actual type
# weights. Identical moment systems are computed just once.
def signatures(n,d):
    singles=n-2-2*d
    out=Counter()
    def walk(k,r1,r2,D,S,R):
        if k==6:
            out[R+r1+r2,D,S]+=1
            return
        a,b=((1,1),(1,2),(2,2))[k//2]
        for j in range(1+min((r1//((a==1)+(b==1)) if 1 in (a,b) else 100),
                             (r2//((a==2)+(b==2)) if 2 in (a,b) else 100))):
            walk(k+1,r1-j*((a==1)+(b==1)),r2-j*((a==2)+(b==2)),
                 D+j*a*b*(k%2==0),S+j*a*b*(k%2==1),R+j)
    walk(0,singles,d,0,0,0)
    return out

# First scan the previously hardest, maximally separated directions,
# then shapes at 0, 1, 2 or 3 identifications below that maximum.
for n,d in ((27,6),(27,5),(30,7)):
    sig=signatures(n,d); mx=max(r for r,nd,ns in sig)
    print("A length, doubled points, largest R:",n,d,mx,flush=True)
    for R in range(mx,mx-4,-1):
        records=[]
        for r,nd,ns in sig:
            if r==R:
                records.append((nd,ns,check(n,d,r,nd,ns)))
        ex=sum(z[2][0]=="exact exclusion" for z in records)
        bounds=[z[2][2] for z in records if z[2][0]=="relaxation feasible"]
        print(" R",R,"moment systems",len(records),"exact exclusions",ex,
              "necessary sparse oriented characters (min/max lower bound)",
              (min(bounds),max(bounds)) if bounds else None,
              "example",records[0],flush=True)
```
