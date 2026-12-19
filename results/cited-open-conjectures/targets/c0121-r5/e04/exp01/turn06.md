```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb

# Test an all-powers row formula, including every layer above the previously
# checked lowest face, for the pair with the strongest sampled multifiber triple.
T=((0,2),(0,6),(2,5),(2,6),(3,5))
U,V=(1,4),(4,7)
E=tuple(1<<(10*i) for i in range(5))
a,b,z,w,y=E
off=512*sum(E)

def unpack(x):
    return tuple((((x+off)>>(10*i))&1023)-512 for i in range(5))

def mul(F,G):
    H={}
    for x,c in F.items():
        for v,k in G.items():
            u=x+v
            H[u]=H.get(u,0)+c*k
    return H

def plus(F,G):
    H=F.copy()
    for x,c in G.items(): H[x]=H.get(x,0)+c
    return H

def shift(F,s):
    return {x+s:c for x,c in F.items()}

def edge(i,j):
    return min(i,j),max(i,j)

def cross(A,B):
    i,j=A; k,l=B
    return i<k<j<l or k<i<l<j

@lru_cache(None)
def pt(A):
    i,j=A
    if j-i in (1,7): return {0:1}
    if A in T: return {E[T.index(A)]:1}
    D=next(D for D in T[::-1] if cross(A,D))
    k,l=D
    return shift(plus(mul(pt(edge(i,k)),pt(edge(j,l))),
                      mul(pt(edge(i,l)),pt(edge(j,k)))),-E[T.index(D)])

assert not cross(U,V)
one_z={0:1,z:1}
# With s=wy/(1+z), the two numerators, after removal of (1+z), are
# a(1+s)+bz+wz and (a+w)(1+s)+bz. Check identities without division.
assert shift(pt(U),a+z+w+y)==plus(mul(one_z,{a:1,b+z:1,w+z:1}),{a+w+y:1})
assert shift(pt(V),b+z+w+y)==plus(mul(one_z,{a:1,b+z:1,w:1}),{a+w+y:1,2*w+y:1})
grade=tuple(((-1)**i+(-1)**j)//2 for i,j in T)
assert grade==(1,1,0,1,-1)
for A in (U,V):
    assert {sum(t*v for t,v in zip(grade,unpack(x))) for x in pt(A)}=={
        ((-1)**A[0]+(-1)**A[1])//2}

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def row_formula(d,e,A,B,W,t):
    # A,B,W are the numbers of labels selecting a,b,w, respectively.
    # i counts w's selected from U; t counts selections of the s term.
    # Every a and every w from V permits s: exactly A+W-i eligible labels.
    m=d+e
    assert A+B+W==m
    terms=[C(d,i)*C(e,W-i)*C(A+W-i,t) for i in range(W+1)]
    supp=[i for i,v in enumerate(terms) if v]
    if not supp: return None
    lo,hi=supp[0],supp[-1]
    assert len(supp)==hi-lo+1
    assert all(c*c>=l*r for l,c,r in zip(terms,terms[1:],terms[2:]))
    common=C(m-W,B)
    vals=[common*sum(terms[i]*C(m-t,j-i)
                     for i in range(max(lo,j-m+t),min(hi,j)+1))
          for j in range(lo,hi+m-t+1)]
    return B-m+lo,vals

# Compare the formula to complete Laurent expansions, not just plausible rows.
powers=[(d,m-d) for m in range(2,9) for d in range(1,m)]
powers += [(7,7),(13,4),(4,13)]
Nrows=Ncoeff=Ntriples=0
for d,e in powers:
    m=d+e
    F={0:1}
    for H,k in ((pt(U),d),(pt(V),e)):
        for _ in range(k): F=mul(F,H)
    seen=rows=triples=0; best=None; best_interior=None
    for A in range(m+1):
        for B in range(m-A+1):
            W=m-A-B
            for t in range(m+1):
                row=row_formula(d,e,A,B,W,t)
                if row is None: continue
                q0,vals=row
                fixed=(A-d)*a+(B-e)*b+(W+t-m)*w+(t-m)*y
                assert all(F.get(fixed+(q0+i)*z,0)==v for i,v in enumerate(vals))
                rows+=1; seen+=len(vals); triples+=max(0,len(vals)-2)
                for i,(l,c,r) in enumerate(zip(vals,vals[1:],vals[2:]),1):
                    assert c*c>=l*r and min(l,c,r)>0
                    if best is None or l*r*best[1]>best[0]*c*c:
                        best=(l*r,c*c,unpack(fixed+(q0+i)*z),(l,c,r),t)
                    if 0<t<m and (best_interior is None or l*r*best_interior[1]>best_interior[0]*c*c):
                        best_interior=(l*r,c*c,unpack(fixed+(q0+i)*z),(l,c,r),t)
    assert seen==len(F)
    Nrows+=rows; Ncoeff+=seen; Ntriples+=triples
    if m>=14:
        def fmt(rec):
            return str(Fraction(rec[0],rec[1])),rec[2:]
        print("powers",d,e,"all x3 rows/coefficients/triples",rows,seen,triples,
              "global max (ratio,center,triple,t)",fmt(best),
              "interior max",fmt(best_interior),flush=True)
print("Ptolemy comparisons: products / full x3 rows / coefficients / positive triples",
      len(powers),Nrows,Ncoeff,Ntriples)
print("All-powers certificate: the unshifted row polynomial is")
print("C(m-W,B)*(1+z)^(m-t)*sum_i C(d,i)C(e,W-i)C(A+W-i,t) z^i.")
print("The i-sequence is interval-supported and log-concave: its positive successive")
print("ratio is (d-i)/(i+1) * (W-i)/(e-W+i+1) * (A+W-i-t)/(A+W-i),")
print("a product of nonincreasing factors. Multiplication by (1+z) preserves")
print("interval support and log-concavity. All directions except z are grading-singletons.")
```
