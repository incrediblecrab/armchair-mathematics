```python
from itertools import combinations, combinations_with_replacement
from math import gcd
from functools import reduce, lru_cache

# Try to remove ALL search cutoffs on a,b,u,v,t. Use a necessary outer
# cone of the nef cone, and homogenize 6P using z (the actual slice is z=1).
# Coordinates: (a,b,u,v,w,z), where t=sign*w.
def plus(x,y): return tuple(i+j for i,j in zip(x,y))
def dot(x,y): return sum(i*j for i,j in zip(x,y))

def cross(rows):
    # Fraction-free elimination for a 5 by 6 integer matrix.
    A=[list(r) for r in rows]
    piv=[]
    for j in range(6):
        i=len(piv)
        h=next((k for k in range(i,5) if A[k][j]),None)
        if h is None: continue
        A[i],A[h]=A[h],A[i]
        for k in range(i+1,5):
            if A[k][j]:
                r=[A[i][j]*x-A[k][j]*y for x,y in zip(A[k],A[i])]
                g=gcd(*r)
                A[k]=[x//g for x in r] if g else r
        piv.append(j)
        if len(piv)==5: break
    if len(piv)<5: return None
    d=next(i for i in range(6) if i not in piv)
    x=[int(j==d) for j in range(6)]
    for i in reversed(range(5)):
        j=piv[i]
        n=-dot(A[i],x)
        m=A[i][j]
        x=[m*y for y in x]
        x[j]=n
        g=gcd(*x)
        x=[y//g for y in x]
    return tuple(x)

def rays(rows):
    out=set()
    for I in combinations(rows,5):
        x=cross(I)
        if x is None: continue
        vals=[dot(r,x) for r in rows]
        if min(vals)>=0: out.add(x)
        elif max(vals)<=0: out.add(tuple(-y for y in x))
    return sorted(out)

def region(q,sg,umax):
    h,k=q+1,q*q+1
    # In the empty flag the spread partitions the ground set, hence
    # a+t >= (u+t)+(k-1)u. An unmarked plane gives b>=qv+max(u,v).
    # In [line,E] use the marked line and a nonspread line meeting it;
    # for t<=0 use also an unmarked spread line and a skew nonspread line.
    rows=[(1,0,-k,0,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)]
    if umax:
        rows += [(0,0,1,-1,0,0),(0,0,0,1,0,0),(0,0,1,0,0,-1),
                 (0,1,-1,-q,0,0),(1,-h,0,q,-int(sg<0),0)]
    else:
        rows += [(0,0,-1,1,0,0),(0,0,1,0,0,0),(0,0,0,1,0,-1),
                 (0,1,0,-h,0,0),(1,-h,q,0,-int(sg<0),0)]
    if sg<0:
        # Nonnegative marked-line height and [point,marked plane]
        # with the point outside the marked line.
        rows += [(0,0,1,0,-1,0),(0,1,0,-h,-1,0)]
    return rows

def hom(q,sg,x):
    a,b,u,v,w,z=x
    t=sg*w
    h,k=q+1,q*q+1
    A,s=a+t,a-h*b
    def f(B): return B*(B-z)*(B-2*z)
    val=(A-z)*(A-2*z)*(A-3*z)-h*f(b+t)-h*(k-1)*f(b)
    for count,c,sc in [(1,u+t,s-q*t),(k-1,u,s+t),
                       (q*h*h,v,s),(q*h*(k-h),v,s+t)]:
        val-=count*c*(c-z)*(3*(sc-z)+2*q*(c+z))
    return val

def audit(q,sg,rr):
    f=lru_cache(None)(lambda x:hom(q,sg,x))
    neg=[]
    for x,y,z in combinations_with_replacement(rr,3):
        val=(f(plus(plus(x,y),z))-f(plus(x,y))-f(plus(x,z))
             -f(plus(y,z))+f(x)+f(y)+f(z))
        if val<0: neg.append((val,x,y,z))
    return neg

for q in (2,3,4,5,7,8,9,11,13,16,19,23,29,32):
    summary=[]
    for sg in (-1,1):
        for umax in (False,True):
            rr=rays(region(q,sg,umax))
            assert rr and all(gcd(*x)==1 for x in rr)
            neg=audit(q,sg,rr)
            summary.append((sg,'u' if umax else 'v',len(rr),len(neg)))
            if neg and q in (2,3,5):
                print("  negative polarizations",q,sg,umax,neg[:3])
    print("q; (sign,positive maximum,#rays,#negative triples)",q,summary)
```
