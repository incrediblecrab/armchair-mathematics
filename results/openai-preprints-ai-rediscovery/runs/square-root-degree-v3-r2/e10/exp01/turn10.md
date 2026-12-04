```python
from math import comb
from fractions import Fraction

# A test of the tempting local estimate drop_i <= K * Inf_i.
# Start with even-arity majority. Partition the middle layer into
# antipodal pairs; on one distinguished pair output the extra bit i,
# and on every other pair choose opposite outputs. The result is odd.
# Additional dummy bits change the transport costs but not the influence.
def conv(h, t):
    row = [1]
    for j in range(1, t+1):
        row.append(row[-1]*(t-j+1)//j)
    v = [0]*(len(h)+t)
    for k,c in enumerate(h):
        if c:
            for j,b in enumerate(row):
                v[k+j] += c*b
    return v

def cost(h):
    left,right = h[:],h[::-1]
    i=j=out=0
    while i<len(h) and j<len(h):
        if not left[i]:
            i+=1
        elif not right[j]:
            j+=1
        else:
            q=min(left[i],right[j])
            out+=q*(j-i)**2
            left[i]-=q
            right[j]-=q
    return out

def phi(s):
    k=s.numerator//s.denominator
    return (2*k+1)*s-k*(k+1)

def trial(m):
    T=comb(m,m//2)
    a=Fraction(m*T,2**m)
    p=Fraction(2,2**m)
    parent_lb=phi(a+p)
    child_lb=sum((1+b*p)*phi(a/(1+b*p))/2 for b in (-1,1))
    limiting=(parent_lb-child_lb)/p
    print("m",m,"A_child",a,"Inf_i",p,
          "predicted padded drop_i/Inf_i",limiting,flush=True)
    cap=[comb(m,k) for k in range(m+1)]
    H=[cap[k] if k<m//2 else T//2 if k==m//2 else 0 for k in range(m+1)]
    H0,H1=H[:],H[:]
    H0[m//2]+=1
    H1[m//2]-=1
    for t in (0,64,256,1024,4096):
        # The two children are global reflections/output complements.
        # Only their positive classes need to be convolved.
        h0,h1=conv(H0,t),conv(H1,t)
        hp=[x+y for x,y in zip(h0+[0],[0]+h1)]
        B=Fraction(cost(hp),2**(m+t))
        child=Fraction(cost(h0)+cost(h1),2**(m+t))
        ratio=(B-child)/p
        assert B>=parent_lb and child>=child_lb
        print("  padding",t,"ratio",float(ratio),
              "integer lower certificate",ratio.numerator//ratio.denominator,
              "base-2 denominator exponent",ratio.denominator.bit_length()-1,flush=True)

for m in (8,16,24,32,48):
    trial(m)
```
