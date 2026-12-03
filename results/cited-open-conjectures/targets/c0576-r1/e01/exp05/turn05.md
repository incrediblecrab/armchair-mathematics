```python
from fractions import Fraction as F
from itertools import combinations
from math import comb

# Sharpen the q=2 certificate by retaining c <= min(b,t/2,z/3).
# With a normalized to 1, 63*c^2*(1-5*c) <= 63*c/20.
def dot(x,y):
    return sum(i*j for i,j in zip(x,y))
def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def vertices(rows):
    out=set()
    for (x,r),(y,s),(z,t) in combinations(rows,3):
        A,B,C=cross(y,z),cross(z,x),cross(x,y)
        d=dot(x,A)
        if not d: continue
        v=tuple(F(r*i+s*j+t*k,d) for i,j,k in zip(A,B,C))
        if all(dot(n,v)<=h for n,h in rows): out.add(v)
    return out
base=[((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),
      ((6,0,1),1),((0,7,0),2),((0,0,3),1)]
# First comes from averaging the empty flag, second from the exterior singleton
# (three copies each of x+y>=t and x+v>=b), third likewise.
extra=[((0,14,7),5),((3,3,0),1),((11,8,0),3)]
W=[(1,0,0),(0,F(1,2),0),(0,0,F(1,3))]
def cubic(v):
    b,t,z=v
    return 126*b**3+21*t**3+7*z**3
certs=[]
for n in range(4):
    for ix in combinations(range(3),n):
        rows=base+[extra[i] for i in ix]
        winners=[]
        for w in W:
            cell=rows+[(tuple(i-j for i,j in zip(w,u)),0) for u in W if u!=w]
            vs=vertices(cell)
            winners.append(max((cubic(v)+F(63,20)*dot(w,v),v) for v in vs))
        K=max(h for h,_ in winners)
        if K<1:
            certs.append((n,ix,K,winners))
    if certs: break
print("short coupled q=2 bounds (row indices, K, cell maxima with witnesses):")
for _,ix,K,win in certs: print(ix,K,win)
# Prefer inequalities with shorter direct flag derivations.
_,chosen,K2,_=min(certs,key=lambda rec:(max(rec[1],default=-1),rec[2]))
print("chosen q=2 rows and K:",chosen,K2)

def Klarge(q):
    k,m=q+1,q*q+q+1
    return F(3*m*q*q,k**5)+F(4*k*q,m*m)+max(F(m,q*q*k),F(m*(2*q+1),k**4))
def C3(x): return x*(x-1)*(x-2)//6
def euler(q,a,c,b,t,z):
    k,m=q+1,q*q+q+1
    N=m*k
    s=a-(m-1)*b-q*t-z
    return (C3(a-1)-N*(m-1)*C3(b)-N*q//2*C3(t)-m*C3(z)
            -N*(c*(c-1)//2*(s-1)+2*(m+q-1)*C3(c+1)))

# All a from 1 through a rigorously determined cutoff, not just minimal big a.
# Scan a SUPERSET of the nef tuples; a finite minimum therefore gives a lower bound.
for q,target in [(2,77),(3,764),(4,3850)]:
    k,m=q+1,q*q+q+1
    K=K2 if q==2 else Klarge(q)
    cutoff=4
    while (1-K)*C3(cutoff-1)<=target: cutoff+=1
    best=None; winners=[]; count=0
    for a in range(1,cutoff):
        for c in range(1,a//(k*k)+1):
            for b in range(c,a//(m-1)+1):
                for t in range(2*c,2*a//m+1):
                    for z in range(k*c,min(a//k,a-(m-1)*b)+1):
                        if m*(q*t+z)>(2*q+1)*a: continue
                        if q==2 and (3*(b+t)>a or 11*b+8*t>3*a): continue
                        p=euler(q,a,c,b,t,z)
                        count+=1
                        if best is None or p<best: best,winners=p,[]
                        if p==best: winners.append((a,c,b,t,z))
    print("q, K, tail starts, tail lower bound, tuples before tail, min, minimizers:",
          q,K,cutoff,(1-K)*C3(cutoff-1),count,best,winners)
    assert best==target
    # Baseline feasibility for arbitrary q: for intervals with upper endpoint proper
    # allocate one unit per newly contained mark onto an endpoint outside the lower flat.
    # For intervals ending at E, compute the required budgets for explicit orbit weights.
    u,v=F(2*q,2*q+1),F(k,2*q+1)
    assert k*u+v==k and u+2*v==2 and u+v>=1
    budgets=(m*(u+v),k*q+k,(m-1)+k,k*k,2*k,k)
    a0=-(-max(budgets).numerator//max(budgets).denominator)
    assert winners==[(a0,1,1,2,k)]
# At q>=5 both Klarge(q) and its four summands' upper envelopes decrease,
# while a >= m*(3q+1)/(2q+1) >= its q=5 value (or just a>=k^2).
print("q>=5: K <=",Klarge(5),"; with just a>=36, P >=",(1-Klarge(5))*C3(35))
```
