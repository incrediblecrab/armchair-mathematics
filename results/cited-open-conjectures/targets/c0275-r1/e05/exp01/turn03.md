```python
from itertools import combinations as C
from math import prod, gcd
from functools import reduce
from collections import Counter

# Independent audit of the central input, without assuming the HW multiplicity:
# test whether bounded rows of A^{-1} supply full-flat resonant kernel vectors,
# and whether their face lifts are killed by the ENTIRE central matrix.
ring = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
R = dict(zip(C(range(9),3), (1 if x=="+" else -1 for x in ring), strict=True))
ch = {}
for a in C(range(11),4):
    s = tuple(i for i in a if i<8)
    ch[a] = R[s] if len(s)==3 else R[s+(8,)] if len(s)==2 else 0
E=(1<<11)-1
def mask(a):
    return sum(1<<i for i in a)
def ix(a):
    return [i for i in range(11) if a>>i&1]
def alt(a):
    if len(set(a))!=len(a):
        return 0
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])*ch[tuple(sorted(a))]
coc=set()
for a in C(range(11),3):
    v=[alt(a+(i,)) for i in range(11)]
    s,p=mask(i for i,x in enumerate(v) if x),mask(i for i,x in enumerate(v) if x>0)
    if s:
        coc.update(((s,p),(s,s^p)))
cir=set()
for a in C(range(11),5):
    v=[(-1)**i*ch[a[:i]+a[i+1:]] for i in range(5)]
    s,p=mask(i for i,x in zip(a,v) if x),mask(i for i,x in zip(a,v) if x>0)
    if s:
        cir.add((s,min(p,s^p)))
top=sorted(p for p in range(E+1) if all((p&s) not in (a,s^a) for s,a in cir))
assert len(top)==264

def solve(A,cols):
    n,m=len(A),len(cols)
    H=[row+[int(i==b) for b in cols] for i,row in enumerate(A)]
    prev=1
    for k in range(n-1):
        p=H[k][k]
        assert p
        for i in range(k+1,n):
            c=H[i][k]
            H[i][k+1:]=[(p*x-c*y)//prev for x,y in zip(H[i][k+1:],H[k][k+1:])]
        prev=p
    den=H[-1][n-1]
    result=[]
    for j in range(m):
        x=[0]*n
        for i in reversed(range(n)):
            x[i]=(den*H[i][n+j]-sum(H[i][k]*x[k] for k in range(i+1,n)))//H[i][i]
        h=reduce(gcd,x,abs(den))
        result.append((den//h,[(k,c//h) for k,c in enumerate(x) if c]))
    return result

def rankmod(A,p=65521):
    H=[[x%p for x in row] for row in A]
    n=len(H)
    r=0
    for j in range(len(H[0])):
        i=next((k for k in range(r,n) if H[k][j]),None)
        if i is None:
            continue
        H[r],H[i]=H[i],H[r]
        inv=pow(H[r][j],-1,p)
        for k in range(r+1,n):
            c=H[k][j]*inv%p
            if c:
                H[k][j:]=[(a-c*b)%p for a,b in zip(H[k][j:],H[r][j:])]
        r+=1
        if r==n:
            break
    return r

for J,d in [(255,3),(1792,2),(E,4)]:
    O=E^J
    e=1<<max(ix(J))
    local=sorted({p&J for p in top})
    pos=[p for p in local if p&e]
    # Restricted nonzero covectors at infinity are conformal compositions
    # of restrictions of global cocircuits having no e in their support.
    dirs={(s&J,a&J) for s,a in coc if s&J and not s&e}
    B=[i for i,p in enumerate(pos) if not any(p&s==a for s,a in dirs)]
    outside=sorted({p&O for p in top if all(((p&O)|t) in top for t in local)})
    # Check that these full stars coincide exactly with the covectors of support O.
    # Composition with a tope conformal on O exhausts the face supports below it.
    faces=set()
    for p in top:
        supp=0
        for s,a in coc:
            if not s&J and p&s==a:
                supp|=s
        if supp==O:
            faces.add(p&O)
    assert set(outside)==faces
    ds=[i+2 for i in range(11)]
    L=prod(ds[i] for i in ix(J^e))
    sep=[prod(ds[i] for i in ix(u&(J^e))) for u in range(E+1)]
    A=[[L//sep[p^q] for q in pos] for p in pos]
    sign=(-1)**d
    X=solve(A,B)
    for idx,(den,x) in zip(B,X):
        assert all(sum(c*A[i][j] for i,c in x)==den*int(j==idx) for j in range(len(pos)))
    # Set b_e=L, giving b_J=1; keep all other finite b_i=1/(i+2).
    # w is an integer multiple of the entire 264 x 264 central Gram kernel.
    scale=prod(ds[i] for i in ix(E^e))
    w=[scale*(L if u&e else 1)//prod(ds[i] for i in ix(u&~e)) for u in range(E+1)]
    lifts=[]
    for out in outside:
        for den,x in X:
            z=[(out|pos[i],c) for i,c in x]+[(out|(J^pos[i]),sign*c) for i,c in x]
            assert all(sum(c*w[p^q] for p,c in z)==0 for q in top)
            lifts.append(z)
    # A times each positive half is a nonzero multiple of a distinct unit vector;
    # outside stars are disjoint. Thus all lifted vectors are rationally independent.
    # Modular rank in the two antipodal sectors supplies the matching lower bound.
    half=[p for p in top if p&e]
    ranks=[rankmod([[w[p^q]+s*w[p^q^E] for q in half] for p in half]) for s in (1,-1)]
    assert sum(ranks)+len(lifts)==len(top)
    print("Flat",ix(J),"local feasible/bounded",len(pos),len(B),
          "stars",len(outside),"ranks mod 65521 (+,-)",ranks,
          "exact central nullity",len(lifts),
          "global kernel pairings checked",len(lifts)*len(top),flush=True)
```
