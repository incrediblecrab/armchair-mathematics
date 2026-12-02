```python
import sympy as S
q,n,L,I,t,z = S.symbols("q n L I t z")
A=(q-1)**2*(q+1)*(q**2+1)*(q**2+q+1)
a=A*(1-n-L+I)
b=(-2*q**7+3*q**4+3*q**3-3
   +n*(q**7-q**5-3*q**4-3*q**3+q**2+q+2)
   +L*(q**7-q**6-q**5-2*q**4-2*q**3+3)
   +I*(q**2+q+1)*(q**4+q**3+q-2))
c=1-q**4-q**3+n*q*(q-1)*(q+1)**2+L*(q**6+q**5-1)+I*q*(q+1)
F=S.Poly(4*a-2*q*b+q*q*c,n,L,I)
k,u,v,w=[F.coeff_monomial(i) for i in (1,n,L,I)]
def shifted(f,h):
    return S.Poly(f.subs(q,z+h),z).all_coeffs()[::-1]
# L >= n for a spanning finite linear space: its point-line incidence matrix
# times its transpose is J + diag(deg(p)-1), positive definite.
# Every point lies on at most q+1 spanned lines, so I <= (q+1)n.
# Test the whole outer region (including its interior), not just observed bases.
g=S.expand(u+v+(q+1)*w)
for label,f in [('I slope',w),('minus L slope',-v),('minus n slope',-g),
                ('margin at n=4',-k-4*g),
                ('triangle margin',-k-3*u-3*v-6*w)]:
    print(label,'at q=4+z, constant first:',shifted(f,4))
for Q in (2,3):
    print('small q',Q,'separator coefficients',[f.subs(q,Q) for f in (k,u,v,w)])
    for N in range(3,Q*Q+1):
        # Additional elementary constraints from pair counting. Each s-point
        # line has s(s-1)/2 pairs, s<=min(q,n-1).
        from math import comb
        P=comb(N,2)
        mx=min(Q,N-1)
        vals=[]
        for ell in range(max(N,(P+comb(mx,2)-1)//comb(mx,2)),min(P,Q*(Q+1))+1):
            lo=max(2*ell,(2*P+mx-2)//(mx-1))
            hi=min(mx*ell,(Q+1)*N,P+ell)
            for ii in range(lo,hi+1):
                vals.append(tuple(int(f.subs({q:Q,n:N,L:ell,I:ii})) for f in (a,b,c))+(ell,ii))
        if vals:
            print(N,'min D, L, I',min((B*B-4*A*C,ell,ii) for A,B,C,ell,ii in vals),
                  'max 4G',max(4*A-2*Q*B+Q*Q*C for A,B,C,ell,ii in vals))

# Curvature of the actual discriminant to guide exact constrained minimization.
# Use the Gram matrix of its homogeneous quadratic part, without full expansion.
V=[(S.diff(a,j),S.diff(b,j),S.diff(c,j)) for j in (L,I)]
def ip(v,w):
    return v[1]*w[1]-2*(v[0]*w[2]+w[0]*v[2])
U,VV=V
h11,h12,h22=ip(U,U),ip(U,VV),ip(VV,VV)
print('half-Hessian determinant',S.factor(h11*h22-h12**2))
print('h11 at q=2+z',shifted(h11,2))
print('h22 at q=2+z',shifted(h22,2))
```
