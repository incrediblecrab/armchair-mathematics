```python
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod

# Audit the grouped identity, not just its sign, on the whole finite
# remainder. Compute the full determinant from (8.4), the unit-only
# determinant from its differential recurrence, and the mixed correction
# independently from the residues. Arithmetic in the two determinants
# uses y=t/2; the residue uses t throughout.
cut = 63
H = [F(0)]
for n in range(1, cut+2):
    H.append(H[-1]+F(1,n))

def moment(n):
    v = [1,0,0,0,0]
    for h in range(1,n+1):
        v = [(n+1-h)*v[k]+(2*h*v[k-1] if k else 0) for k in range(5)]
    return v

full = [moment(n) for n in range(cut+1)]
unit = []
w = [[int(d==k==0) for k in range(5)] for d in range(5)]
for n in range(1,cut+2):
    unit.append([sum(row[k] for row in w) for k in range(5)])
    v = [[(n+d)*row[k]-(2*d*row[k-1] if k else 0) for k in range(5)]
         for d,row in enumerate(w)]
    w = [row.copy() for row in v]
    for d in range(1,5):
        for k in range(d,5):
            w[d][k] += 2*v[d-1][k-1]
            if k>=3: w[d][k] -= 8*v[d-1][k-3]
            if k>=4: w[d][k] -= 8*v[d-1][k-4]

def dets(entries):
    @cache
    def det(J):
        if not J: return (1,0,0,0,0)
        i = len(J)-1
        a=b=c=d=e=0
        for j,n in enumerate(J):
            v,w,x,y,z = entries[i+n]
            h,k,l,m,p = det(J[:j]+J[j+1:])
            s = (-1)**(i+j)
            a+=s*v*h
            b+=s*(v*k+w*h)
            c+=s*(v*l+w*k+x*h)
            d+=s*(v*m+w*l+x*k+y*h)
            e+=s*(v*p+w*m+x*l+y*k+z*h)
        return a,b,c,d,e
    return det

def lists(prefix,start,r,budget):
    if not r:
        yield prefix
    else:
        for j in range(start,(budget-comb(r,2))//r+1):
            yield from lists(prefix+(j,),j+1,r-1,budget-j)

def residue(J):
    r=len(J)
    B,C3=comb(r,2),comb(r,3)
    X,Y,U=(sum(x**k for x in J) for k in (1,2,3))
    E=F(Y+(2*r-1)*X,2)+B+2*C3
    mixed=(B+4)*E-(r-1)*X-4*C3-B
    triple=F(0)
    for x in J:
        n=x+1
        den=prod(x-y for y in J if y!=x)
        R1,R2,R3=[F(prod(x+s-y for y in J if y!=x),den) for s in (1,2,3)]
        mixed+=n*(H[n]-1)*(R1*(E+x+r)-(n+1)*R2)
        mixed-=F(11*x**3+42*x**2+31*x,24)*R3
        triple-=F(n*(n-1)*(n+4),24)*R3

    # Independent expansion of -[z^-1]u(z)Q(z+3)/Q(z)/6 at infinity.
    q=[1,0,0,0,0]
    for x in J:
        n=x+1
        q=[q[k]+sum(3*n**(j-1)*q[k-j] for j in range(1,k+1))
           for k in range(5)]
    assert triple==-F(q[4]+3*q[3]-4*q[2],72)
    if r>=2:
        # Positive symmetric-polynomial lower bound in 24*8 units.
        h=r-2
        L192=(80*h**5+445*h**4+906*h**3+743*h*h+178*h+72
              +(336*h**3+876*h*h+780*h+40)*X
              +8*(15*h*h+24*h+27)*Y
              +8*(72*h+75)*((X*X-Y)//2)
              +56*U+144*(X*Y-U))
        assert 192*mixed>=L192>0,(J,mixed,L192)
    return mixed,triple

df,du=dets(full),dets(unit)
count=0
spurious=[]
least=None
for r in range(1,9):
    B=comb(r,2)
    for J in lists((),0,r,cut-1-B):
        D=B+sum(J)
        if D<8: continue
        f=df(J)
        W0=prod(factorial(x) for x in J)*prod(y-x for i,x in enumerate(J) for y in J[i+1:])
        assert W0==f[0]
        c4=F(f[4],16)
        u4=F(du(J)[4],16)
        row=B*F(f[1]-W0,2)
        mixed,triple=residue(J)
        assert row>=0 and c4==u4+row+mixed*W0,(J,c4,u4,row,mixed*W0)
        assert 1152*c4>=W0*D**4,(J,D,c4,W0)
        if u4<=0:
            spurious.append((D,tuple(range(r)),J,W0,u4,triple*W0,mixed*W0,row,c4))
        item=(c4,D,tuple(range(r)),J)
        if least is None or item<least: least=item
        count+=1
print("complete finite identity audits",count,"minimum full (c4,D,I,J)",least)
print("D,I,J,c0,unit c4,isolated +3 contribution,total mixed contribution,row correction,full c4")
for item in sorted(spurious): print(*item)
```
