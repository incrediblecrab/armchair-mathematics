```python
from math import prod, isqrt

# Independent genus-3 log certificate: compute kD and (k+134)D
# directly by interpolation at P, without a Jacobian addition chain.
p = 17
M = p*p
g = 3
e = (-2223375,-1778700,-1617000,711480,847000,1270500,1617000)
def mul(a,b):
    if not a or not b: return []
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j] += x*y
    return [t%M for t in c]
def rem(a,u):
    a = a[:]
    while len(a)>=len(u):
        j=len(a)-len(u); h=a[-1]
        for i,t in enumerate(u): a[j+i]=(a[j+i]-h*t)%M
        a.pop()
    return a+[0]*(len(u)-1-len(a))
class Singular(Exception): pass
def solve(A,b):
    a=[r[:]+[v] for r,v in zip(A,b)]
    n=len(a)
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][i]%p),None)
        if k is None: raise Singular()
        a[i],a[k]=a[k],a[i]
        h=pow(a[i][i],-1,M)
        a[i]=[t*h%M for t in a[i]]
        for k in range(n):
            if k!=i:
                h=a[k][i]
                a[k]=[(s-h*t)%M for s,t in zip(a[k],a[i])]
    return [r[-1] for r in a]
def quotient(a,b,u):
    cols=[rem([0]*i+b,u) for i in range(len(u)-1)]
    return solve(list(map(list,zip(*cols))),rem(a,u))
f=[1]
for z in e: f=mul(f,[-z,1])
Y0=isqrt(prod(-z for z in e))
Y=[Y0%M]
for i in range(1,270):
    h=(f[i] if i<len(f) else 0)-sum(Y[j]*Y[i-j] for j in range(1,i))
    Y.append(h*pow(2*Y[0],-1,M)%M)
assert (mul(Y,Y)[:len(Y)]==f+[0]*(len(Y)-len(f)))
def divisor(n):
    # A+B*y vanishes to order n at P and has a pole of order n+g
    # at infinity. Conjugating its remaining g zeros gives n[P-infty].
    ell=n+g; m=ell//2; h=(ell-2*g-1)//2
    assert h>=0
    if ell%2:
        rows=range(m+1,n)
        B=solve([[Y[i-j] for j in range(h)] for i in rows],
                [-Y[i-h] for i in rows])+[1]
    else:
        rows=range(m,n)
        B=solve([[Y[i-j] for j in range(h+1)] for i in rows],
                [-int(i==m) for i in rows])
    A=[-v%M for v in mul(B,Y)[:m+1]]
    if ell%2==0: assert A[m]==1
    aa=mul(A,A); fb=mul(f,mul(B,B))
    norm=[((aa[i] if i<len(aa) else 0)-(fb[i] if i<len(fb) else 0))%M
          for i in range(ell+1)]
    assert not any(norm[:n]) and norm[-1] in (1,M-1)
    u=[t*norm[-1]%M for t in norm[n:]]
    v=quotient(A,B,u)
    vv=mul(v,v)
    assert not any(rem([(z-(vv[i] if i<len(vv) else 0))%M for i,z in enumerate(f)],u))
    return u,v
def red(D): return tuple(tuple(v%p for v in row) for row in D)
for k in range(4,120):
    try:
        D,E=divisor(k),divisor(k+134)
        R2,R67=divisor(k+2),divisor(k+67)
        assert red(D)==red(E) and red(R2)!=red(D) and red(R67)!=red(D)
        u,v=D
        if not u[0]%p: continue
        quotient([1],[i*t%M for i,t in enumerate(u) if i],u)
        H=quotient([((b-a)%M)//p for b,a in zip(u,E[0])],
                   [2*t%M for t in v],u)
    except Singular: continue
    H0=tuple(t%p for t in H)
    digit=[]
    for j in range(g):
        digit.append(H[-1]%p)
        H=rem([0]+H,u)
    print("k",k,"kD mod 289",D,"(k+134)D mod 289",E)
    print("kD mod 17",red(D),"(k+2)D",red(R2),"(k+67)D",red(R67))
    print("H ascending",H0,"log(134D)/17 mod 17",digit)
    assert digit==[12,10,6]
    break
else: raise RuntimeError("no transverse interpolation chart")

B=(0,1,3,11,22,25,32,36)
translated={tuple(i+j for i in A) for A in (B,tuple(36-i for i in reversed(B)))
            for j in range(57-36)}
print("oriented translates of the eight-index exclusion in [0,56]",len(translated))
```
