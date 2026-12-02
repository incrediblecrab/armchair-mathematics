```python
from math import comb

# Test an all-rank certificate: expand at leg sizes m_i=1+u_i.
# R[k,s] is the coefficient of a specified squarefree u-monomial of
# degree s BEFORE deletion; only R[k,0] needs the tip correction.
# Try resolving each R[k,s] into polynomials propagated by Eulerian
# differential operators, with weights nonnegative on x<0.
K = 36
C = [[comb(i,j) for j in range(i+1)] for i in range(K+1)]

def trim(f):
    while len(f)>1 and f[-1]==0:
        f.pop()
    return f

def addto(f,g,weight=1,shift=0):
    if len(f)<len(g)+shift:
        f.extend([0]*(len(g)+shift-len(f)))
    for i,v in enumerate(g):
        f[i+shift] += weight*v

def mul(f,g):
    v = [0]*(len(f)+len(g)-1)
    for i,w in enumerate(f):
        addto(v,g,w,i)
    return trim(v)

def T(m,f):
    # T_m f = (1+m*x)f + x(1-x)f'
    v = [0]*(len(f)+1)
    for i,c in enumerate(f):
        v[i] += (i+1)*c
        v[i+1] += (m-i)*c
    return trim(v)

A = [[1]]
B,D = [],[]
for k in range(K+1):
    A.append(T(k,A[k]))
    b,d = [0],[0]
    for j in range(k+1):
        addto(b,A[j],C[k][j],k-j)
        addto(d,A[j],(-1)**(k-j)*C[k][j])
    B.append(trim(b))
    D.append(trim(d))

W = {}
flat = {}
identities = 0
for k in range(1,K+1):
    basis = [mul(B[j],D[k-j]) for j in range(k+1)]
    for s in range(k+1):
        R = [0]
        for j in range(s,k+1):
            addto(R,basis[j],C[k-s][j-s])
        R = trim(R)

        # Independent check from the penultimate-flat recursion of Thm 4.1.
        f = B[k][:]
        if s==0:
            addto(f,[1]*(k+1),-1)
        for j in range(max(s,1),k-1):
            addto(f,mul(flat[j,s],[0]+[1]*(k-j-1)),C[k-s][j-s])
        flat[k,s] = trim(f)
        target = R[:]
        if s==0:
            assert R==A[k+1]
            addto(target,mul([1,1],A[k]),-1)
        assert f==trim(target), (k,s,"flat recursion")

        if s==0:
            continue
        rhs = [0]
        for j in range(s+1):
            if k>s:
                W[k,s,j] = T(k,W[k-1,s,j])
            elif j==0:
                W[k,s,j] = A[k]
            elif j==s:
                W[k,s,j] = [0]+A[k]
            else:
                W[k,s,j] = T(k-1,W[k-1,s-1,j])
            addto(rhs,W[k,s,j],(-1)**j*C[s][j],j)
        # Exact identity in Z[x]; (-x)^j/(1-x)^s > 0 for x<0.
        assert mul(R,[(-1)**j*C[s][j] for j in range(s+1)])==trim(rhs), (k,s)
        identities += 1
        if k==4 and s==2:
            print("Example R[4,2] and W[4,2,j] in ascending x:",
                  R,[W[k,s,j] for j in range(s+1)])
print("Verified flat recursion and R[k,0]=A[k+1] through k =",K)
print("Verified exact Eulerian-operator identities for",identities,"(k,s) pairs")

# Core all-rank sign lemma, symbolically checked on the generators of
# f/A_m = c+d*x+sum lambda_v*x/(x+v), v>0. At A_{m+1}(r)=0,
# T_{m+l}(f)(r)/(r*A_m(r)) = (1-r)h'(r)+l*h(r), h=f/A_m.
import sympy as S
r,v = S.symbols("r v")
for ell in (0,1):
    print("ell",ell,"brackets for h=1,r,r/(r+v):",
          [S.factor((1-r)*S.diff(h,r)+ell*h) for h in (1,r,r/(r+v))])
```
