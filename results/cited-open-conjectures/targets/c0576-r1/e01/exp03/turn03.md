```python
from itertools import combinations_with_replacement
from functools import reduce
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# Certify a whole range of field sizes by polynomial arithmetic, not
# interpolation: z=q-16. A nonzero polynomial with nonnegative
# coefficients is strictly positive on z>0.
R,z=ring("z",ZZ)
O,I=R.zero,R.one
q=z+16
K=q*q+q+1
N=(q+1)*(q*q+1)
n=( (q*q+1)*K-3*K+3, 3*K-6, 2 )
assert sum(n)==(q*q+1)*K-1
def sign(p):
    if not p: return 0
    co=list(p.values())
    if min(co)>=0: return 1
    if max(co)<=0: return -1
    raise ValueError("unresolved polynomial sign: "+str(p))
def nn(p): return all(c>=0 for c in p.values())

rows=[(1,-1,0,0,0,0),(1,0,-1,0,0,0)]
def lower(i,profiles):
    for p in profiles:
        row=[0]*6
        row[i]=1
        row[3:]=[-x for x in p]
        rows.append(tuple(row))
lower(1,[(0,q+1,0),(0,q-1,2)])
lower(2,[(q+1,0,0),(q-2,3,0),(q,0,1),(q-1,1,1)])
lower(0,[(K,0,0),(q*q,q+1,0),(q*q-q,2*q,1),((q-1)**2,3*q-3,2)])
for j in range(3):
    row=[1,-j,-(q+1-j),0,0,0]; row[3+j]=q
    rows.append(tuple(row))
rows=[tuple(R(x) for x in row) for row in rows]
rays=[(tuple(I if i==j else O for j in range(6)),63^(1<<i)) for i in range(6)]
sizes=[]
for ix,row in enumerate(rows,6):
    vals=[sum((x*y for x,y in zip(row,r)),O) for r,m in rays]
    signs=[sign(v) for v in vals]
    keep=[(r,m|((1<<ix) if not s else 0)) for (r,m),s in zip(rays,signs) if s>=0]
    for i,(r,m) in enumerate(rays):
        if signs[i]<=0: continue
        for j,(s,l) in enumerate(rays):
            if signs[j]>=0: continue
            common=m&l
            if common.bit_count()<4: continue
            if any(k not in (i,j) and mt&common==common for k,(t,mt) in enumerate(rays)): continue
            v=tuple(vals[i]*y-vals[j]*x for x,y in zip(r,s))
            g=reduce(lambda a,b:a.gcd(b),v)
            if sign(g)<0: g=-g
            keep.append((tuple(x.exquo(g) for x in v),common|(1<<ix)))
    rays=keep
    sizes.append(len(rays))
print("symbolic DD sizes for q>16:",sizes,flush=True)
rs=[r for r,m in rays]
assert all(sign(r[0])==1 for r in rs)
S=[tuple(r[0]-j*r[1]-(q+1-j)*r[2] for j in range(3)) for r in rs]
T=[11*r[0]-2*(3*r[1]+(N-3)*r[2])+(2*q-3)*sum(n[j]*r[3+j] for j in range(3)) for r in rs]
Q={}
for i,k in combinations_with_replacement(range(len(rs)),2):
    x,y=rs[i],rs[k]
    Q[i,k]=(-12*x[0]*y[0]+6*(3*x[1]*y[1]+(N-3)*x[2]*y[2])
             +3*sum(n[j]*(S[i][j]*y[3+j]+S[k][j]*x[3+j]+2*x[3+j]*y[3+j]) for j in range(3)))
h=q+1
bad=[0]*4
first={}
triples=0
for i,k,l in combinations_with_replacement(range(len(rs)),3):
    x,y,w=rs[i],rs[k],rs[l]
    abc=x[0]*y[0]*w[0]
    V=abc-3*x[1]*y[1]*w[1]-(N-3)*x[2]*y[2]*w[2]
    for j in range(3):
        b,c,d=x[3+j],y[3+j],w[3+j]
        V-=n[j]*(S[i][j]*c*d+S[k][j]*b*d+S[l][j]*b*c+2*q*b*c*d)
    A=6*V
    B=Q[i,k]*w[0]+Q[k,l]*x[0]+Q[i,l]*y[0]
    C=2*(T[i]*y[0]*w[0]+T[k]*x[0]*w[0]+T[l]*x[0]*y[0])
    D=-36*abc
    # Coefficients in t after setting a=q+1+t in the polarized
    # numerator. Check every coefficient as a polynomial in z.
    for idx,f in enumerate((A,3*A*h+B,(3*A*h+2*B)*h+C,((A*h+B)*h+C)*h+D)):
        if not nn(f):
            bad[idx]+=1
            if idx not in first: first[idx]=(i,k,l,str(f))
    triples+=1
print("mixed triples",triples,"bad coefficient counts",bad,"first exceptions",first)
```
