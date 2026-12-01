```python
from math import prod
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R,z,u,v=ring("z,u,v",ZZ)
q,X,Y=z+2,1+u,1+v
one,zero=R.one,R.zero
def P(s,t):
    return prod((q**h-1 for h in range(s+1,t+1)),start=one)

def layer(s,t,full,Z):
    if t==full:
        return P(min(s,full-1),full-1)
    gauss=one if s in (0,t) else (q+1 if t==2 else q*q+q+1)
    return gauss*prod((q**(3-h)*Z-1 for h in range(s,t)),start=one)

types=sorted([(i+j+k,i,j,k) for i in range(3) for j in range(4-i)
              for k in range(3)]+[(4+k,2,4,k) for k in range(2)])
F=[]
H=[zero,zero,zero]
for r,I,J,K in types:
    f=[one if not r else zero,zero,zero]
    t1=q**(3-I)*X if I<2 else one
    t2=q**(3-J)*Y*t1 if J<4 else one
    for (s,i,j,k),g in F:
        if s>=r or i>I or j>J or k>K:
            continue
        d=r-s
        m=(-1)**(d+1)*layer(i,I,2,X)*layer(j,J,4,Y)*t1**(J-j)*t2**(K-k)
        if k==0 and K==1:
            m*=q+1
        for e in range(3):
            f[e]+=m*sum(g[max(0,e-d):e+1],zero)
    F.append(((r,I,J,K),f))
    d=6-r
    m=(-1)**(d+1)*P(min(I,1),1)*P(min(J,3),3)
    for e in range(3):
        H[e]+=m*sum(f[max(0,e-d+1):e+1],zero)
A,B,C=H[0],H[1]-5*H[0],H[2]-3*H[1]+5*H[0]
def summary(g):
    return (len(g),sum(c<0 for c in g.values()),min(g.values()),g.get((0,0,0),0),
            tuple(max(t[i] for t in g) for i in range(3)))
print("label: #terms,#negative,min nonzero,const,degrees")
# If L>0, AM-GM implies B^2>(16/3)AC without multiplying any two gammas.
L=3*q*B-6*A-2*q*q*C
for label,g in (("L",L),("G(-q)",A-q*B+q*q*C),
                ("-9G(-q/3)",3*q*B-9*A-q*q*C),
                ("3B^2-16AC",3*B**2-16*A*C)):
    print(label,summary(g),flush=True)
def leading(g):
    h=max(i for i,j,k in g)
    return h,R.from_dict({(0,j,k):c for (i,j,k),c in g.items() if i==h})
h,a=leading(A)
j,b=leading(B)
k,c=leading(C)
print("leading degrees",h,j,k,"common profile?",b==4*a,c==3*a,
      "profile equals X^5 Y^5?",a==X**5*Y**5)
```
