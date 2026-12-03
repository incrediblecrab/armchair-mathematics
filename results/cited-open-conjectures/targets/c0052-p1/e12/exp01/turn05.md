```python
from functools import cache
from math import comb
from collections import Counter
import numpy as np

# Independent transfer, without the determinant or an orbit-basis change.
# Write p=x-1, q=y^2+z^2, s=yz. If v=uU, solving for V,W gives
# Q(v)=V^2+W^2=((1+v^2)q+4vs)/(1-v^2)^2,
# B(v)=VW=((1+v^2)s+vq)/(1-v^2)^2,
# U-1=p+uB(v), and v=u(1+p)+u^2 B(v).
S = [[(a,b,c) for a in range(6) for b in range(6-a)
      for c in range(e,6-a-b,2)] for e in (0,1)]

@cache
def h(b,c,i,j):
    # [v^i s^j] Q(v)^b B(v)^c with q=1 (homogeneity recovers q).
    if i<0 or j<0 or j>b+c:
        return 0
    if not b+c:
        return int(i==j==0)
    if b:
        return (sum((k+1)*h(b-1,c,i-k,j) for k in range(0,i+1,2))
                +sum(4*((k+1)//2)*h(b-1,c,i-k,j-1) for k in range(1,i+1,2)))
    return (sum((k+1)*h(0,c-1,i-k,j-1) for k in range(0,i+1,2))
            +sum(((k+1)//2)*h(0,c-1,i-k,j) for k in range(1,i+1,2)))

@cache
def lag(b,c,l,k,C):
    # Lagrange coefficient for H=Q^b B^c:
    # binom(k,l)/k [v^(k-1) s^C] H'(v) B(v)^l.
    if l==0:
        return h(b,c,k,C)
    v=sum(i*h(b,c,i,j)*h(0,l,k-i,C-j)
          for i in range(1,k+1) for j in range(max(0,C-l),min(C,b+c)+1))
    v*=comb(k,l)
    assert v%k==0
    return v//k

@cache
def M(r,e):
    dest=S[e^(r%2)]
    out=np.zeros((len(S[e]),len(dest)),dtype=object)
    for m,(a,b,c) in enumerate(S[e]):
        for n,(A,B,C) in enumerate(dest):
            for j in range(a+1):
                # j selects B(v) factors from (p+uB(v))^a.
                l=B+C-b-c-j
                k=r-j-l
                g=A-a+j
                if l<0 or k<l or not 0<=g<=k-l:
                    continue
                out[m,n]+=comb(a,j)*comb(k-l,g)*lag(b,c+j,l,k,C)
    return out

T=np.zeros((len(S[1]),3),dtype=object)
for j in range(3):
    T[S[1].index((0,4-2*j,2*j+1)),j]=1

def tails(beta=(),size=0,F=T):
    yield beta,size,F
    for r in range(1,12-size):
        yield from tails((r,)+beta,size+r,M(r,1^((r+size)%2))@F)

def stack(r0,e):
    L=[M(r0+2*n,e) for n in range(17)]
    first=[]
    while len(L)>1:
        first.append(L[0])
        L=[b-a for a,b in zip(L,L[1:])]
    assert not np.any(L[0])
    return np.vstack(first)

stacks={(r0,e):stack(r0,e) for r0 in (12,13) for e in (0,1)}
small={9:[],11:[]}
counts=Counter()
extrema={}
def certify(mode,D):
    # Checking C>0 and L=16A-4B+C<0 directly also eliminates lambda:
    # 4*disc(F+lambda G)=(2*B-C)^2-C*L with B,C,L of the mixture.
    a,b,c=D[:,:,0],D[:,:,1],D[:,:,2]
    L=16*a-4*b+c
    nz=np.any(D!=0,axis=(0,2))
    assert np.all(c>=0) and np.all(c[0,nz]>0)
    assert np.all(L<=0) and np.all(L[0,nz]<0)
    counts[mode,"suffixes"]+=1
    counts[mode,"zero"]+=int(sum(~nz))
    counts[mode,"quadratic"]+=int(sum(nz))
    if np.any(nz):
        lo=int(min(c[0,nz]))
        hi=int(max(L[0,nz]))
        if mode not in extrema:
            extrema[mode]=(lo,hi)
        else:
            extrema[mode]=(min(lo,extrema[mode][0]),max(hi,extrema[mode][1]))

for beta,size,F in tails():
    if size in small:
        a,b,c=F[S[0].index((0,0,0))]+F[S[0].index((1,0,0))]
        small[size].append((16*a-4*b+c,b*b-4*a*c,beta,(a,b,c)))
    for r in range(12-size,12):
        e=1^((r+size)%2)
        certify("finite",(M(r,e)@F)[None,:,:])
    for r0 in (12,13):
        e=1^((r0+size)%2)
        certify("Newton",(stacks[r0,e]@F).reshape(16,len(S[e]),3))

for n,records in small.items():
    print("N",n,"words",len(records),
          "max (16Gamma(-1/4), disc, word, gamma)",max(records),
          "min disc",min(v[1] for v in records))
print("independent transfer counts",dict(counts))
print("extrema (minimum positive leading coefficient, maximum nonzero-row L) at base",extrema)
```
