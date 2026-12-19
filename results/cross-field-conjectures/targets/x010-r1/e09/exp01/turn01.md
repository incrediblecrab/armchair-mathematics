```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, isqrt
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

slopes = list(map(F, ("1/2","2/3","1","3/2","2","5/2")))
target = F(8,5)
D = 1 << 112

def roots(a,b,c):
    den = lcm(a.denominator,b.denominator,c.denominator)
    a,b,c = (int(z*den) for z in (a,b,c))
    if not a:
        return [] if not b else [F(-c,b)]
    g = gcd(gcd(abs(a),abs(b)),abs(c)) * (1 if a>0 else -1)
    a,b,c = a//g,b//g,c//g
    d = b*b-4*a*c
    if d<0:
        return []
    k = isqrt(d)
    if k*k==d:
        return list({F(-b+k,2*a),F(-b-k,2*a)})
    return [(a,b,c,sg) for sg in (-1,1)]

def interval(z):
    if isinstance(z,F):
        return z,z
    a,b,c,sg = z
    k = isqrt((b*b-4*a*c)*D*D)
    return tuple(sorted(F(-b*D+sg*m,2*a*D) for m in (k,k+1)))

def aff(x,h,I):
    return tuple(sorted(x+h*w for w in I))

def dictionary(t,s,e):
    V = [(F(2),F(-2)), (1+e,1-t*e), (1-e,1+t*e),
         (F(-2),F(2)), (-1-e,-1+s*e), (-1+e,-1-s*e)]
    sites = [(("V",i),((x,x),(y,y))) for i,(x,y) in enumerate(V)]
    for i,(x,y) in enumerate(V):
        X,Y = V[(i+1)%6]
        h,k = X-x,Y-y
        assert x*Y-y*X>0
        assert all(h*(v-y)-k*(u-x)>=0 for u,v in V)
        Z = set()
        for b,c in ((h,x),(k,y),(-k*h+3*h*k,-k*x+3*h*y)):
            Z.update(roots(F(0),b,c))
        for u,v in V:
            # K_(u,v)(x+h*z,y+k*z) = a*z^2+b*z+c
            Z.update(roots(2*h*k,2*(x*k+y*h)-3*u*k+v*h,
                           2*x*y-3*u*y+v*x))
        for z in sorted(Z,key=lambda z: interval(z)[0]):
            lo,hi = I = interval(z)
            if hi<=0 or lo>=1:
                continue
            assert 0<lo<=hi<1
            sites.append((("E",i,z),(aff(x,h,I),aff(y,k,I))))
    return sites

def lp(S):
    x = np.array([[float((a+b)/2) for a,b in I] for _,I in S])
    n = len(x)
    edges = list(combinations(range(n),2))
    m = n+len(edges)+1
    E = np.zeros((2*n+1,m))
    for i,p in enumerate(x):
        E[2*i:2*i+2,i] = -p*[1,3]
    for j,(a,b) in enumerate(edges,n):
        E[2*a:2*a+2,j] = x[a]-x[b]
        E[2*b:2*b+2,j] = x[b]-x[a]
    E[-1,:n] = 1
    G = np.zeros((2,m))
    G[:,:n] = -x.T**2
    G[:,-1] = 1
    c = np.zeros(m)
    c[-1] = -1
    opt = dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10)
    r = linprog(c,A_eq=E,b_eq=np.r_[np.zeros(2*n),1],
                A_ub=G,b_ub=[0,0],method="highs-ds",options=opt)
    if not r.success:
        r = linprog(c,A_eq=E,b_eq=np.r_[np.zeros(2*n),1],
                    A_ub=G,b_ub=[0,0],method="highs-ipm",options=opt)
    return r,edges

def rational_witness(S,r,edges):
    if not r.success or -r.fun<1.6-1e-9:
        return None
    n = len(S)
    active = list(np.flatnonzero(r.x[:n]>1e-11))
    wires = [ab for ab,w in zip(edges,r.x[n:-1]) if w>1e-11]
    active = sorted(set(active).union(i for ab in wires for i in ab))
    if any(a!=b for i in active for a,b in S[i][1]):
        return None
    xy = [tuple(sp.Rational(a.numerator,a.denominator) for a,b in S[i][1])
          for i in active]
    loc = {v:i for i,v in enumerate(active)}
    k = len(active)
    eqmom = [j for j in (0,1) if r.ineqlin.residual[j]<1e-8]
    M = sp.zeros(2*k+1+len(eqmom),k+len(wires)+1)
    rhs = sp.zeros(M.rows,1)
    rhs[2*k] = 1
    for i,(u,v) in enumerate(xy):
        M[2*i,i],M[2*i+1,i],M[2*k,i] = -u,-3*v,1
        for h,j in enumerate(eqmom,2*k+1):
            M[h,i],M[h,-1] = xy[i][j]**2,-1
    for col,(a,b) in enumerate(wires,k):
        i,j = loc[a],loc[b]
        for h in (0,1):
            d = xy[i][h]-xy[j][h]
            M[2*i+h,col],M[2*j+h,col] = d,-d
    sol = list(sp.linsolve((M,rhs)))
    if not sol or any(v.free_symbols for v in sol[0]):
        return None
    w = sp.Matrix(sol[0])
    if M*w!=rhs or min(w)<0:
        return None
    A,B = [sum(w[i]*xy[i][h]**2 for i in range(k)) for h in (0,1)]
    if min(A,B)<sp.Rational(8,5):
        return None
    return (min(A,B),A,B,[(S[i][0],w[j]) for j,i in enumerate(active)],
            [(S[a][0],S[b][0],w[k+j]) for j,(a,b) in enumerate(wires)])

def sq(I):
    a,b = I
    return (0 if a<=0<=b else min(a*a,b*b), max(a*a,b*b))

def dual_check(S,r):
    n = len(S)
    den = 1<<46
    rat = lambda x: F(round(float(x)*den),den)
    alpha = min(F(1),max(F(0),rat(-r.ineqlin.marginals[0])))
    R = [tuple(map(rat,p)) for p in (-r.eqlin.marginals[:-1]).reshape(n,2)]
    delta = F(0)
    for i,j in combinations(range(n),2):
        diff = [(a-d,b-c) for (a,b),(c,d) in zip(S[i][1],S[j][1])]
        work = sum(min((R[i][k]-R[j][k])*w for w in diff[k]) for k in (0,1))
        dist = sum(sq(I)[0] for I in diff)
        assert dist>0
        delta = max(delta,-work/dist)
    delta = F(-((-delta*den)//1),den)
    bounds = []
    for i,(_,I) in enumerate(S):
        u,v = I
        bounds.append((alpha+delta)*sq(u)[1]+(1-alpha+3*delta)*sq(v)[1]
                      +max(R[i][0]*w for w in u)+max(3*R[i][1]*w for w in v))
    C = F(-((-max(bounds)*den)//1),den)
    return C,alpha,delta,R

counts = Counter()
extrema = {}
examples = []
separators = []
for N in (16,64,256):
    for t,s in combinations(slopes,2):  # swapped slopes are exactly related by x -> -x
        S = dictionary(t,s,F(1,N))
        r,edges = lp(S)
        if not r.success:
            print("LP failure",N,t,s,r.message)
            continue
        C,alpha,delta,R = dual_check(S,r)
        if C<target:
            separators.append((C,N,t,s,alpha,delta,[(z,U) for (z,_),U in zip(S,R)]))
        witness = None
        for name,T in (("vertices",S[:6]),("rational",[
                    z for z in S if all(a==b for a,b in z[1])]),("full",S)):
            rr,ee = (r,edges) if T==S else lp(T)
            witness = rational_witness(T,rr,ee)
            if witness:
                break
        status = name if witness else "unresolved"
        counts[status]+=1
        if witness:
            examples.append((N,t,s,status,witness))
        key = (float(C-target),t,s)
        extrema.setdefault(N,[]).append(key)
        print(f"1/{N} {str(t):>3} {str(s):>3} |S|={len(S):2} "
              f"LP-8/5={-r.fun-1.6:+.10g} alpha={float(alpha):.7f} "
              f"certUpper-8/5={float(C-target):+.10g} lower={status}")
print("Exact lower-witness counts:",dict(counts))
for N,rr in extrema.items():
    print("certified upper-gap extrema",N,min(rr),max(rr))
if separators:
    C,N,t,s,alpha,delta,vec = min(separators,key=lambda z:z[0])
    print("EXACT SEPARATION: eps,t,s,C,alpha,delta =",F(1,N),t,s,C,alpha,delta)
    print("U_i = R_i + delta*x_i; edge roots are in the directed edge parameter.")
    for z,U in vec:
        print(z,*U)
if examples:
    N,t,s,name,w = min(examples,key=lambda z:len(str(z[-1])))
    print("Example exact lower witness: eps,t,s,subset =",F(1,N),t,s,name)
    print("min,A,B,masses,cables =",w)
```
