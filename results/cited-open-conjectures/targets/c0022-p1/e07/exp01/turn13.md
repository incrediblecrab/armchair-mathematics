```python
from fractions import Fraction as F
from collections import defaultdict
from math import comb

# Check the potential Galois exception on realized graphs. If beta is
# irrational, an automorphism moving beta must move E(theta_1): beta
# is recovered from that idempotent's cosines. Conjugation preserves
# every zero/nonzero Krein coefficient, so there must be a SECOND
# Q-order. Test the large-diameter twice-Q-polynomial graph families,
# keeping their different first idempotents separate. No formal dual
# is counted as a graph.
def audit(b,c,eigen):
    d=len(b)
    b=list(b)+[0]
    c=[0]+list(c)
    k=b[0]
    assert len(eigen)==d+1 and eigen[0]==k
    assert all(x>y for x,y in zip(eigen,eigen[1:]))
    shells=[1]
    for i in range(d):
        h,r=divmod(shells[-1]*b[i],c[i+1])
        assert r==0
        shells.append(h)
    U=[]
    for x in eigen:
        v=[F(1),F(x,k)]
        for i in range(1,d):
            v.append(((x-k+b[i]+c[i])*v[-1]-c[i]*v[-2])/b[i])
        assert (x-k+c[d])*v[-1]==c[d]*v[-2]
        U.append(v)

    # In the normalized cosine basis the coefficient's sign/support
    # is the sign/support of this shell-weighted triple product.
    orders={}
    for h in range(1,d+1):
        nbr=[[] for _ in U]
        for j in range(d+1):
            for l in range(j+1,d+1):
                f=sum(n*x*y*z for n,x,y,z in zip(shells,U[h],U[j],U[l]))
                assert f>=0
                if f:
                    nbr[j].append(l)
                    nbr[l].append(j)
        if sum(map(len,nbr))!=2*d or max(map(len,nbr))>2:
            continue
        path=[0]
        while True:
            new=[j for j in nbr[path[-1]] if j not in path]
            if len(new)!=1: break
            path.append(new[0])
        if len(path)==d+1:
            assert path[1]==h
            G=[x-y for x,y in zip(U[h],U[h][1:])]
            B={ (G[j]+G[j+2])/G[j+1] for j in range(d-2) if G[j+1]}
            assert len(B)==1
            beta=B.pop()
            assert all(G[j]+G[j+2]==beta*G[j+1] for j in range(d-2))
            orders[h]=(tuple(path),beta)
    assert 1 in orders
    u=U[1]
    g=[(a-b)/(1-u[1]) for a,b in zip(u,u[1:])]
    R=[F(i*i)*(1-u[1])/(1-u[i]) for i in range(1,d+1)]
    assert all(x<y for x,y in zip(R,R[1:]))
    return orders,g,R

def family(name,d,r=0):
    I=range(d)
    J=range(1,d+1)
    n=2*d+1
    if name=="cube":
        return [d-i for i in I],list(J),[d-2*j for j in range(d+1)]
    if name=="half":
        return ([comb(n-2*i,2) for i in I],[comb(2*i,2) for i in J],
                [((n-2*j)**2-n)//2 for j in range(d+1)])
    if name=="fold":
        return [n-i for i in I],list(J),[n-4*j for j in range(d+1)]
    Q=r*r
    S=lambda i:(Q**i-1)//(Q-1)
    return ([r*Q**i*S(d-i) for i in I],[S(i) for i in J],
            [r*S(d-j)-S(j) for j in range(d+1)])

counts=defaultdict(int)
for d in range(5,15):
    for name,r in [("cube",0),("half",0),("fold",0),("unitary",2),
                   ("unitary",3),("unitary",4)]:
        orders,g,R=audit(*family(name,d,r))
        Q=r*r
        if name=="unitary":
            assert g==[F(1,Q**i) for i in range(d)]
            assert orders[1][1]==Q+F(1,Q)
            assert R[-1]==F(d*d*(Q-1)*Q**(d-1),Q**d-1)
        elif name=="fold":
            assert g==[F(d-i,d) for i in range(d)]
        else:
            assert g==[F(1)]*d
        counts[name,len(orders)]+=1
        if d in (6,7) and r in (0,2):
            print(name,"d",d,"r",r,"Q-orders as (first adjacency rank, path, beta):",
                  [(j,path,str(beta)) for j,(path,beta) in orders.items()],
                  "correct R_d:",str(R[-1]))
print("counts by family and number of Q-orders:",dict(counts))
print("Only the path beginning with rank 1 is relevant; no interior maximum.")
```
