```python
from itertools import combinations_with_replacement

# Write s=b0, t=b1-b0, x=c0-3s, y=c1-3s-2t,
# q=a-(2N-1)s-Nt. These four heights s,t,x,y are nonnegative.
# The two pair-flag bounds and the monochromatic empty-flag bound give
#   q >= max((N/2-1)x+(N/2)y, (N-1)y, (N/2)x-(N/2-1)s-Nt).
# Use just these necessary bounds, so an exclusion covers every nef tuple.
def generators(n):
    j = n//2
    # If x<=y, the second bound dominates. For y<=x<=H, the
    # first dominates, where H=j*y+(j-1)*s+n*t. In this sector
    # x-y is distributed among capacities (j-1)y,(j-1)s,nt.
    # This gives the two endpoint rays for each of y,s,t.
    # For x>=H, add the pure x ray with q=j*x.
    transformed = [
        (0,0,0,0,1), (0,0,0,1,n-1), (0,0,1,1,n-1),
        (1,0,0,0,0), (0,1,0,0,0), (0,0,j,1,j*j),
        (1,0,j-1,0,(j-1)**2), (0,1,n,0,n*(j-1)), (0,0,1,0,j)
    ]
    R = []
    for s,t,x,y,q in transformed:
        v = ((2*n-1)*s+n*t+q, s,s+t,3*s+x,3*s+2*t+y)
        for z in ([0,t] if t else [0]):
            R.append(v+(z,))
    assert len(R) == 11
    return R

def F(n,v):
    a,b0,b1,c0,c1,z=v
    j=n//2
    assert n*(n-1)*(n-2)%12 == n*n*(n-1)%4 == 0
    f=(a-z)*(a-2*z)*(a-3*z)
    for count,c in ((n*(n-1)*(n-2)//12,c0),(n*n*(n-1)//4,c1)):
        f-=count*c*(c-z)*(c-2*z)
    for count,b,W in ((n*(n-1),b0,(j-1)*c0+j*c1),
                      (n*n,b1,(n-1)*c1)):
        f+=count*(3*(z-a+W)*b*(b-z)-2*(n-2)*b*(b-z)*(b+z))
    return f

def add(v,w):
    return tuple(a+b for a,b in zip(v,w))

triples=list(combinations_with_replacement(range(11),3))
def entries(n):
    R=generators(n)
    f=[F(n,v) for v in R]
    pair={(i,j):F(n,add(R[i],R[j])) for i,j in
          combinations_with_replacement(range(11),2)}
    return [F(n,add(add(R[i],R[j]),R[k]))-pair[i,j]-pair[j,k]-pair[i,k]
            +f[i]+f[j]+f[k] for i,j,k in triples]

# With N=4+2h each polarized entry is a polynomial of degree <=6:
# a has degree <=2, c_i degree <=1, and b_i,z are constant.
# Its forward differences at zero are its coefficients in binom(h,d),
# which is nonnegative for every integer h>=0.
samples=[entries(4+2*h) for h in range(8)]
coeffs=[]
for column in zip(*samples):
    dif=list(column)
    coeff=[]
    while dif:
        coeff.append(dif[0])
        dif=[b-a for a,b in zip(dif,dif[1:])]
    assert coeff.pop()==0
    coeffs.append(coeff)

print("triples",len(triples),"coefficients",7*len(triples),
      "identically zero triples",sum(not any(c) for c in coeffs))
for d,col in enumerate(zip(*coeffs)):
    print("order",d,"negative",sum(v<0 for v in col),
          "zero",col.count(0),"positive",sum(v>0 for v in col),
          "range",(min(col),max(col)))
bad=[(tr,c) for tr,c in zip(triples,coeffs) if min(c)<0]
print("triples failing coefficientwise certificate",len(bad),bad[:6])
```
