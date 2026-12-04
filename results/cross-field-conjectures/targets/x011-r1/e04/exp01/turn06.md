```python
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb
import sympy as sp

# Independent replay of the replacement n=4,6 certificates and the n=8
# certificate. Build the actual knot polynomials in the power basis, then
# convert to Bernstein form and subdivide by exact de Casteljau averaging.
s, t = sp.symbols("s t")
def poly(x):
    return sp.Poly(x, s, t, domain=sp.QQ)

def bern(P):
    terms = [(i,j,F(c)) for (i,j),c in P.terms()]
    assert all(i<=4 and j<=2 for i,j,c in terms)
    return [[sum(c*F(comb(a,i),comb(4,i))*F(comb(b,j),comb(2,j))
                 for i,j,c in terms if i<=a and j<=b)
             for b in range(3)] for a in range(5)]

def halves(row):
    l, r = [], []
    while row:
        l.append(row[0])
        r.append(row[-1])
        row = [(a+b)/2 for a,b in zip(row,row[1:])]
    return l, r[::-1]

def quarters(grid):
    for half in zip(*(halves(list(col)) for col in zip(*grid))):
        for quarter in zip(*(halves(list(row)) for row in zip(*half))):
            yield quarter

def squares(n,slabs):
    beta = F(n*comb(n,n//2),2**n)
    U = n/beta**2-1
    assert n*(1+U)<n*n
    stat=Counter()
    for k,a,b in slabs:
        r=poly(a+(b-a)*s)
        atoms=sorted([(abs(2*j-k),1 if 2*j>=k else -1,F(comb(k,j),2**k))
                      for j in range(k+1)],key=lambda z:z[0]+F(z[1],2))
        Z=[r*sign+c for c,sign,w in atoms]+[poly(n)]
        D=poly(n)-(r+k)**2*F(1,n)
        W=F(0)
        C=poly(0)
        tail=sum((z*w for z,(_,_,w) in zip(Z,atoms)),poly(0))
        for i,(_,_,w) in enumerate(atoms):
            W+=w
            C+=Z[i]**2*w
            tail-=Z[i]*w
            tau=Z[i]+poly(t)*(Z[i+1]-Z[i])
            V=tau**2*W-C
            L=tau*W+tail
            H=(D+V)*beta**2-D*L**2
            stat["squares"]+=1
            stack=[(bern(H),bern(V-D*U),0)]
            while stack:
                h,v,d=stack.pop()
                if min(map(min,h))>=0:
                    stat["H"]+=1
                elif min(map(min,v))>=0:
                    stat["excluded"]+=1
                else:
                    assert d<12,(n,k,a,b,i)
                    stack.extend((hh,vv,d+1) for hh,vv in zip(quarters(h),quarters(v)))
                    continue
                stat["depth"]=max(stat["depth"],d)
    return stat

# h<=1: verify both shell identities directly from the sign distribution,
# then check the quadratic in h at each extreme e/h^2 via Bernstein signs.
for n,slope in [(4,F(9,14)),(6,F(4,5))]:
    signs=list(product((-1,1),repeat=n))
    zero=[z for z in signs if not sum(z)]
    p=F(len(zero),2**n)
    beta=n*p
    alpha=F(n,n-1)*p
    U=n/beta**2-1
    for i in range(n):
        assert F(sum(z[i]*((sum(z)>0)-(sum(z)<0)) for z in signs),2**n)==p
        for j in range(n):
            assert F(sum(z[i]*z[j] for z in zero),len(zero))==(
                1 if i==j else -F(1,n-1))
    assert beta>slope and (beta-slope)**2>=slope**2*(1+U)
    minima=[]
    for v in (1,F(1,n)):
        def gap(h):
            return (2*(2-h)*slope+alpha*h*(1-v)*(2-h)/U
                    -(2-v*h)*(alpha*(2-h)+(1-alpha)*h))
        a,m,b=map(gap,[F(0),F(1,2),F(1)])
        minima.append(min(a,2*m-(a+b)/2,b))
    assert min(minima)>0
    print("shell replay",n,"endpoint-polynomial minima",*minima)

def Ubound(n,B,smax):
    return (smax-B)/(smax+B-n) if smax>B else F(0)

def quadcert(n,v,D,U):
    B=F(n*comb(n,n//2),2**n)**2
    assert 0<D<B and U>0
    weights=Counter(abs(sum(e*a for e,a in zip(sig,v)))
                    for sig in product((-1,1),repeat=n))
    z=sorted(weights)
    L=sum(F(weights[x],2**n)*x for x in z)
    assert L**2<=B
    w=C=F(0)
    tested=0
    for j,x in enumerate(z):
        p=F(weights[x],2**n)
        w+=p
        C+=p*x*x
        L-=p*x
        if w*x*x-C>U*D: break
        cap2=(U*D+C)/w
        if j+1<len(z): cap2=min(cap2,z[j+1]**2)
        assert cap2>=x*x
        # H(tau) = A*tau^2 - 2*E*tau + G.
        A=w*(B-D*w)
        E=D*w*L
        G=B*(D-C)-D*L**2
        assert A>0 and E>=0
        tested+=1
        if E<=A*x:
            ok=A*x*x-2*E*x+G>=0
        elif E*E<=A*A*cap2:
            ok=A*G>=E*E
        else:
            c=A*cap2+G
            ok=c>=0 and c*c>=4*E*E*cap2
        if not ok: return False,tested
    return True,tested

# n=4: ell<=5/2 is covered by Jensen (sum a_i^2 <= 2+(1/2)^2).
# Replay the sorted boxes intersecting 5/2<=ell<=3.
stat=Counter()
B=F(9,4)
def visit(lo,hi,d):
    if sum(lo)>3 or sum(hi)<F(5,2):
        stat["outside"]+=1
        return
    lo=[max(a,F(5,2)-(sum(hi)-b)) for a,b in zip(lo,hi)]
    hi=[min(b,3-(sum(lo)-a)) for a,b in zip(lo,hi)]
    for j in range(1,4): lo[j]=max(lo[j],lo[j-1])
    for j in range(2,-1,-1): hi[j]=min(hi[j],hi[j+1])
    if any(a>b for a,b in zip(lo,hi)):
        stat["empty"]+=1
        return
    U=Ubound(4,B,sum(x*x for x in hi))
    if not U:
        stat["Jensen"]+=1
        return
    D=4-max(B,sum(x*x for x in lo))
    ok,checks=quadcert(4,hi,D,U)
    stat["checks"]+=checks
    stat["depth"]=max(d,stat["depth"])
    if ok:
        stat["optimized"]+=1
        return
    assert d<15
    j=max(range(4),key=lambda j:hi[j]-lo[j])
    mid=(hi[j]+lo[j])/2
    visit(lo,hi[:j]+[mid]+hi[j+1:],d+1)
    visit(lo[:j]+[mid]+lo[j+1:],hi,d+1)

visit([F(0)]*4,[F(1)]*4,0)
print("n=4 box replay:",dict(stat),flush=True)
assert (stat["optimized"],stat["Jensen"],stat["checks"],stat["depth"])==(49,1,211,10)

# n=6: for ell<=65/16, (1,1,1,1,1/16,0) weakly majorizes a.
B=F(225,64)
v=[1,1,1,1,F(1,16),0]
D=6-B
U=Ubound(6,B,sum(x*x for x in v))
assert (D,U)==(F(159,64),F(125,389))
assert quadcert(6,v,D,U)==(True,1)
print("n=6 low-ell replay:",D,U,"one quadratic passed")
print("n=6 remaining 65/16<=ell<=5:",dict(squares(6,[
    (4,F(j,16),F(j+1,16)) for j in range(1,16)])),flush=True)

res=squares(8,[(k,F(0),F(1)) for k in range(8)])
print("n=8 power-basis replay:",dict(res))
assert res==Counter(squares=36,H=108,excluded=69,depth=5)
print("All replacement small-size certificates replayed.")
```
