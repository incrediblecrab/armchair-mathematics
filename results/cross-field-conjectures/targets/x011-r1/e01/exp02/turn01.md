```python
from itertools import product
from math import isqrt, prod
from collections import Counter
import sympy as sp

# Choi convention: input,B1,B2; J=|w><w|+|XXX w><XXX w|,
# w=(a|000>+b|011>+c|101>+d|110>)/sqrt(N).
a,b,c,d = sp.symbols("a b c d", real=True)
N = a*a+b*b+c*c+d*d
v = sp.Matrix([a,0,0,b,0,c,d,0])
f = v[::-1, :]
J = (v*v.T+f*f.T)/N
assert sp.simplify(sp.Matrix(2,2,lambda i,j: sum(J[4*i+k,4*j+k] for k in range(4)))-sp.eye(2)) == sp.zeros(2)
P = [sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-sp.I],[sp.I,0]]), sp.diag(1,-1)]
T = []
for i in range(2):
    T.append(sp.Matrix(3,3,lambda j,k: sp.factor(sp.trace(J*sp.kronecker_product(
        P[k].T, P[j] if i==0 else sp.eye(2), P[j] if i==1 else sp.eye(2)))/2)))
print("Choi-derived marginal Bloch matrices:", T)
t,u = [[sp.factor(N*M[j,j]) for j in range(3)] for M in T]
for j,k in product(range(3), repeat=2):
    if j != k:
        print("cross-axis square slack", j,k,sp.factor(N**2-t[j]**2-u[k]**2))

# Consequently Q_j=(T1_jj^2+T2_jj^2)/2 has Q_j+Q_k<=1.
# For each choice of largest axis j, Q is dominated by
# (q,1-q,1-q) in that axis order, for some q in [1/2,1].
# This bounds the mean of the two independently optimized Helstrom sums.

H = 1 << 36
U = 8*H
sgns = list(product((-1,1), repeat=3))
def unitbox(v):
    h = sum(k*k for k in v)
    ans = []
    for k in v:
        if not k:
            ans.append((0,0))
        else:
            s = (H*k)**2
            l = isqrt(s//h)
            r = l + (l*l*h != s)
            ans.append((l,r) if k>0 else (-r,-l))
    return ans

def inner(ks, xy, z, gain, mode):
    # Returns enclosures in units 1/U for sum_k E_s[k_g(r-r_tail)].
    lo,hi = [0]*12,[0]*12
    h,l = gain
    for k in ks:
        for s in sgns:
            x,y = [h*sum(v[j]*e for v,e in zip(xy,s)) for j in (0,1)]
            zz = l*(k+sum(v*e for v,e in zip(z,s)))
            if mode=="tie" and zz:
                x=y=0
            box = unitbox((x,y,zz))
            tail = ((k>0)-(k<0))*H
            box[2] = (box[2][0]-tail,box[2][1]-tail)
            for g,e in enumerate((k,*s)):
                for j,(L,R) in enumerate(box):
                    lo[3*g+j] += min(e*L,e*R)
                    hi[3*g+j] += max(e*L,e*R)
    return lo,hi

def coeff(E,A,B,fe,fa,fb):
    assert min(fe,fa,fb)>=0
    return [max(abs(fe*e+fa*l+fb*v),abs(fe*e+fa*r+fb*w))
            for e,l,r,v,w in zip(E,*A,*B)]

def certify(D,beta):
    # Exact Cauchy tangent: (sum sqrt(L_g))^2 <= sum(w_g)*sum(L_g/w_g).
    # RHS affine in q: integer endpoint checks cover the whole interval.
    for j in range(3):
        pairs=[]
        for g in range(4):
            row=D[3*g:3*g+3]
            v=row[j]**2
            h=sum(x*x for x in row)-v
            if v+h:
                pairs.append((v,h))
        if not pairs:
            continue
        for k in (64,32,48,56,40,60,36,52,44,*range(33,64,2)):
            ws=[max(1,isqrt(k*v+(64-k)*h)) for v,h in pairs]
            den=prod(ws)
            A=sum((den//w)*v for w,(v,h) in zip(ws,pairs))
            B=sum((den//w)*h for w,(v,h) in zip(ws,pairs))
            if sum(ws)*max(2*A,A+B) <= 2*den*beta**2:
                break
        else:
            return False
    return True

E=[0]*12
E[2]=U
shapes=[
    ((1,0),(0,1),(-1,-1)),
    ((2,0),(-1,2),(-1,-2)),
    ((1,0),(0,1),(1,0)),
    ((1,0),(-1,0),(0,0)),
    ((2,1),(-1,1),(1,-2)),
]
zs=[(1,1,1),(1,1,0),(1,0,0),(2,1,-1),(0,0,0)]
stats=Counter()
miss=[]
for si,zi,gain,mode in product(range(len(shapes)),range(len(zs)),[(1,4),(1,1),(2,1)],["normalize","tie"]):
    if mode=="tie" and gain!=(1,1): # gain cancels on ties
        continue
    for odd in (0,1):
        A=inner((-1,1) if odd else (0,),shapes[si],zs[zi],gain,mode)
        B=inner((-3,3) if odd else (-2,2),shapes[si],zs[zi],gain,mode)
        s,e,h=(3,1,1) if odd else (2,0,0)
        # With n=m+3 and p=central binomial mass:
        # (m+s)*D_m/p=(m+s)(m+e)*E+(m+s)*A+(m-h)*B.
        # Expand at m=L. Its quadratic coefficient is E (automatically safe).
        holes=[]
        for L in range(1 if odd else 2,42,2):
            D0=coeff(E,A,B,(L+s)*(L+e),L+s,L-h)
            D1=coeff(E,A,B,2*L+s+e,1,1)
            b0=(L+3)*(L+(2 if odd else 1))
            b1=2*L+(5 if odd else 4)
            safe0=certify(D0,U*b0)
            if safe0 and certify(D1,U*b1):
                stats[mode,odd,"all m" if not holes else "tail with holes"]+=1
                break
            if not safe0:
                holes.append(L)
        else:
            holes.append("tail")
            stats[mode,odd,"uncertified tail"]+=1
        if holes:
            miss.append((si,zi,gain,mode,odd,holes))
print("All-seed certificates by encoding and parity:",dict(stats))
print("Unresolved (not violations):",len(miss),miss[:16])

# One fully explicit asymmetric instance, using exactly four independent
# Helstrom directions per receiver, not the common ellipsoid upper bound.
dirs=[(0,0,1),(1,0,1),(0,1,1),(-1,-1,1)]
D=sp.zeros(4,3)
for bits in product((-1,1),repeat=4):
    R=sp.Matrix(1,3,lambda _,j:sum(e*v[j] for e,v in zip(bits,dirs)))
    if R.dot(R):
        D+=sp.Matrix(bits)*R/(16*sp.sqrt(R.dot(R)))
print("n=4 exact Fourier rows:",D)
for M in T:
    M=M.subs({a:4,b:1,c:1,d:2})
    norms=[sp.sqrt(sp.expand((row*M.T).dot(row*M.T))) for row in (D.row(g) for g in range(4))]
    print("S_i = ",sp.Rational(1,2)+sum(norms)/8)
```
