```python
from math import comb
from fractions import Fraction as F

# Test a stronger relaxation: bound the diagonal degrees of the parent
# AND of *every individual* one-bit restriction. Scramble a layer-count
# example by cyclic rotations, using addresses of the same weight.
def phi(x):
    k = x.numerator // x.denominator
    return (2*k+1)*x-k*(k+1)

def class_cost(mu,A):
    # Infinite-dummy-padding cost for a Boolean gate of mean mu and
    # singleton sum A: class residual means A/(1+mu), -A/(1-mu).
    return sum((1+b*mu)*phi(b*A/(1+b*mu))/2 for b in (-1,1) if 1+b*mu)

def run(m):
    d=m+4
    n=d*d
    cap=[comb(n,k) for k in range(n+1)]
    H=[comb(n-1,k) if k<n else 0 for k in range(n+1)]
    row=[comb(n-d,j) for j in range(n-d+1)]
    for j in range(m+1):
        a=4*(-1)**j*comb(2*m,2*j)
        for k,r in enumerate(row,j+2):
            H[k]+=a*r
    assert all(0<=v<=b for v,b in zip(H,cap))
    A0=F(m+2,2)
    assert sum(H)==2**(n-1) and sum((n-2*k)*v for k,v in enumerate(H))==2**(n-1)*A0

    # For each address layer take n*floor(layer_size/n) active addresses,
    # assigning all n rotations equally often. The inactive output is a
    # fresh dictator. Choose odd s and choose active sets on opposite
    # layers by complementation: conditioning on one address bit leaves
    # active mass p unchanged.
    s=2*n.bit_length()+9
    active=[(comb(s,j)//n)*n for j in range(s+1)]
    p=F(sum(active),2**s)
    A=p*A0+(1-p)
    B=class_cost(F(0),A)
    # P_s(t), the active probability under bias t, is even. For data
    # bit i, the conditional diagonal on sign b is
    # P_s(t)[Q(t)+(b-t)Q'(t)/n]+(1-P_s(t))t.
    # An address-bit cofactor has the same two moments (0,A);
    # a fallback-bit cofactor replaces the last t by sign b.
    bins=[(n,p*A0/n),(s,F(0)),(1,1-p)]
    Delta=0
    for mult,a in bins:
        for b in (-1,1):
            C=class_cost(b*a,A-a)
            assert all((A-a)/(1+e*a)//1 == A//1 for e in (-1,1))
            Delta+=F(mult,2)*(B-C)
    assert Delta==(2*(A//1)+1)*A
    cap_diag=d+s
    print("m",m,"data bits",n,"address bits",s,"all one-bit diagonal degrees <=",cap_diag,
          "address failure",float(1-p),"A",float(A),"padded active Δ / cap",float(Delta/cap_diag),
          "certified floor",Delta//cap_diag,flush=True)

for m in (1,5,9,13,17,21,29,37):
    run(m)
```
