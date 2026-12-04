```python
from math import comb
from functools import lru_cache

# An all-characteristic upper test for the *quadratic* budget window.
# L distinct leaves, I binary gates in the pruned output cone.
# delta = sum of (fanout - 1) over non-output gates (count wires).
# A leaf occurs at most product(fanout) <= 2^delta times on unfolding.
@lru_cache(None)
def monomials(v,d,b):
    # Number of possible visible monomials: total degree <= d,
    # individual degree <= b. Inclusion-exclusion on the simplex.
    return sum((-1)**i * comb(v,i) * comb(d-i*(b+1)+v,v)
               for i in range(min(v,d//(b+1))+1))

def costs(m,v,r,c,I):
    L=v+r+c
    s=L+I
    delta=I+1-L
    scale=2*int(v+r<m)  # pay for potentially unused witness bits
    if not v: return {"constant":1}
    if not r: return {"original":s+scale}
    b=2**delta
    N=monomials(v,min(m,v*b),b)
    R=2**r
    ans={
        # Recursive Horner on a downward-closed set: N coefficient
        # leaves, exactly N-1 multiply/add pairs, and v inputs.
        "dense": v+3*N-2,
        # Share scalar, visible and 0,1 input gates. Binary gate j has
        # at most j+1 distinct leaves in its own connected cone.
        "shared evaluation":v+c+2+sum(2**min(r,j+1) for j in range(1,I+1))+R-1+scale
    }
    if delta==0:
        # Read-once: sum children separately. At +, scale each child
        # by 2^(number of bits in the other); at *, just multiply.
        ans["tree"]=L+5*I+scale
    if delta==1:
        # One shared node H with two outgoing wires. Its subtree is
        # read-once. Compute moments M1,M2 over bits inside H.
        # At addition: M1 = nB*A1+nA*B1;
        # M2 = nB*A2+2*A1*B1+nA*B2, with nA,nB the bit counts
        # 2^arity. <=11 gates including the two scalar leaves.
        # At product: componentwise multiply; <=2 gates.
        # Replace both uses of H by z; the rest is a tree with two
        # extra leaves. Sum outside bits in this tree while computing
        # coefficients in z (degree <=2): <=8 gates per internal node
        # since the two child z-degrees sum to <=2. Leaf costs <=2
        # throughout, including inside H. Contract the three output
        # coefficients with M0,M1,M2 (one M0 leaf, 3 mul, 2 add).
        ans["one shared node"]=2*(L+2)+11*I+6+scale
    return ans

first={}
for m in range(1,51):
    worst=0
    misses=[]
    for L in range(1,(m+1)//2+1):
        for I in range(L-1,m-L+1):
            for v in range(L+1):
                for r in range(L-v+1):
                    c=L-v-r
                    u=min(costs(m,v,r,c,I).values())
                    worst=max(worst,u)
                    if u>(m+2)**2:
                        misses.append((v,r,c,I,I+1-L,u))
    if m<=25 or (misses and not first):
        print(m,"uniform upper",worst,"quadratic",(m+2)**2,
              "uncovered profiles",len(misses),
              "examples",misses[:4])
    if misses:
        first[m]=misses
        break
print("First budget not certified:",min(first,default=None))
```


