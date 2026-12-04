```python
from itertools import product, combinations, combinations_with_replacement
from math import comb
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Exact arithmetic in Z[w], w^2+w+1=0.
O, I, w = (0,0), (1,0), (0,1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def mul(x,y):
    a,b=x; c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def pw(x,n):
    r=I
    for _ in range(n): r=mul(r,x)
    return r
def total(seq):
    r=O
    for x in seq: r=add(r,x)
    return r

U=(I,w,pw(w,2))
F=((0,1,2,3),(0,2,1,3))
def point(line,s,t):
    f,u,v=line
    i,j,h,l=F[f]
    x=[O]*4
    x[i],x[j],x[h],x[l]=neg(mul(u,s)),s,neg(mul(v,t)),t
    return x
def equations(line,x):
    f,u,v=line
    i,j,h,l=F[f]
    return add(x[i],mul(u,x[j])),add(x[h],mul(v,x[l]))
def G(k,x):
    return total(mul((a,0),pw(t,4)) for a,t in zip((1,2,4,k),x))

mons=list(combinations_with_replacement(range(4),3))
def packet_rank(lines):
    rows=[]
    for line in lines:
        for t in range(4):       # four distinct parameters determine a binary cubic
            x=point(line,I,(t,0))
            vals=[mul(mul(x[a],x[b]),x[c]) for a,b,c in mons]
            # Regular representation of multiplication by a+b*w over Q.
            rows.append([n for a,b in vals for n in (a,-b)])
            rows.append([n for a,b in vals for n in (b,a-b)])
    doubled=DomainMatrix.from_Matrix(Matrix(rows)).rank()
    assert doubled%2==0
    return doubled//2

for kind in ("planes","quadrics"):
    lines=[(f,u,v) for f,u,v in product(range(2),U,U)
           if ((f==0 or u==I) if kind=="planes" else (u==v or u==mul(w,v)))]
    assert len(lines)==12
    endpoints=[]
    for line in lines:
        A,B=point(line,I,O),point(line,O,I)
        endpoints.append((A,B))
        for t in range(5):       # identity test through degree four
            x=point(line,I,(t,0))
            c=[pw(t,3) for t in x]
            assert total(c)==O
            a,b=mul(x[0],x[3]),mul(x[1],x[2])
            D=(mul(add(c[0],c[1]),add(x[0],x[2])) if kind=="planes" else
               mul(add(a,neg(b)),add(a,neg(mul(w,b)))))
            assert D==O

    intersections=[]
    for l1,l2 in combinations(lines,2):
        a,c=equations(l2,point(l1,I,O))
        b,d=equations(l2,point(l1,O,I))
        assert any(z!=O for z in (a,b,c,d))
        if mul(a,d)==mul(b,c):
            s,t=(neg(b),a) if (a,b)!=(O,O) else (neg(d),c)
            x=point(l1,s,t)
            assert equations(l2,x)==(O,O)
            intersections.append(x)

    for k in range(8,16):
        # On each line G(s,t)=G(A)s^4+G(B)t^4 has four simple roots.
        assert all(G(k,A)!=O and G(k,B)!=O for A,B in endpoints)
        assert all(G(k,x)!=O for x in intersections)
    if kind=="planes":
        witness=[(0,I,v) for v in U]+[(0,w,v) for v in (I,w)]
    else:
        witness=[(0,u,u) for u in U]+[(1,u,u) for u in (I,w)]
    assert all(l in lines for l in witness)
    print(kind,"k=8..15; lines",len(lines),"intersecting pairs",len(intersections),
          "distinct simple points per host",4*len(lines),
          "specified five-packet size and exact char-zero cubic rank",
          (20,packet_rank(witness)),flush=True)

# A single auxiliary link suffices to exclude even unseeded residuals.
degs=(3,3,4)
s=sum(d-1 for d in degs)
t=s-3-1
HX=sum((-1)**len(J)*comb(3+t-sum(J),3)
       for length in range(4) for J in combinations(degs,length) if sum(J)<=t)
nT,cap=3*3*4-22,HX-22+14
print("auxiliary CI: socle degree, test degree, HF; residual length, rank cap:",
      s,t,HX,nT,cap)

def mac(v,j):
    ans=0
    for k in range(j,0,-1):
        if not v: break
        q=k
        while comb(q+1,k)<=v: q+=1
        v-=comb(q,k)
        ans+=comb(q+1,k+1)
    return ans
profiles=[]
def finish(h):
    j=len(h)-1
    if not h[-1]:
        profiles.append(h[:-1])
        return
    # Corollary 2.12 applies starting at degree 3: the Artinian
    # reduction of this finite CI contains a regular sequence of quartics.
    for a in range(mac(h[-1],j)):
        finish(h+(a,))
for a in range(7):
    for b in range(mac(a,2)+1):
        if 1+3+a+b<=cap:
            finish((1,3,a,b))
best=max(map(sum,profiles))
print("nonplanar residual: maximum numerical length and extremal profiles:",
      best,[h for h in profiles if sum(h)==best])
print("planar residual on irreducible cubic: Bezout cap",3*4,
      "; required residual length",nT)
```
