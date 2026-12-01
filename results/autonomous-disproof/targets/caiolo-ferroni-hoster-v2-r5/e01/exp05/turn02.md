```python
from math import prod, comb
from functools import cache

flags = [tuple(i+1 for i in range(6) if T & (1<<i)) for T in range(64)]
stable = [S for S in range(32) if not S & (S<<1)]
W = [[sum((-1)**(6-j-len(flags[T])) for S in stable
          if S.bit_count()==j and not S&T) for T in range(64)] for j in range(4)]

@cache
def G(q,n,k):
    if not 0 <= k <= n: return 0
    return prod(q**(n-h)-1 for h in range(k)) // prod(q**(k-h)-1 for h in range(k))

@cache
def rows(q):
    A = [[0]*7 for _ in range(4)]
    for T,I in enumerate(flags):
        e = prod(G(q,7-a,b-a) for a,b in zip(I,I[1:]))
        for j in range(4):
            A[j][I[0] if I else 0] += W[j][T]*e
    return A

def gamma(q,m,family):
    if family == "slices":
        N = [m*q**(6-i)*G(q,5,i-1)+q**(2*(7-i))*G(q,5,i-2) for i in range(1,7)]
    else:
        N = [G(q,7,i)-m*G(q,6,i)+m*(m-1)//2*G(q,5,i)
             -(m-1)*(m-2)//2*G(q,4,i) for i in range(1,7)]
    return [sum(a*b for a,b in zip(row,[1]+N)) for row in rows(q)]

def mul(*p):
    v=[1]
    for w in p:
        z=[0]*(len(v)+len(w)-1)
        for i,a in enumerate(v):
            for j,b in enumerate(w):
                z[i+j]+=a*b
        v=z
    return v

def discpoly(a,b,c,d):
    terms = [(1,mul(b,b,c,c)),(-4,mul(a,c,c,c)),(-4,mul(b,b,b,d)),
             (-27,mul(a,a,d,d)),(18,mul(a,b,c,d))]
    return [sum(s*p[j] for s,p in terms) for j in range(len(terms[0][1]))]

def transformed(q,family):
    # m=(L+Rt)/(1+t) covers the admissible interval, including endpoints by limits.
    L,R = (2,q) if family=="slices" else (3,q-1)
    lo,hi = gamma(q,L,family),gamma(q,R,family)
    if family=="slices":
        p = list(zip(lo,hi))
    else:
        g1,g2 = gamma(q,L+1,family),gamma(q,L+2,family)
        p = [[2*a,2*(a+b)-(R-L)**2*(e-2*c+a),2*b]
             for a,b,c,e in zip(lo,hi,g1,g2)]
    return discpoly(*p)

assert gamma(2,2,"slices")==[615195,6600833,11353866,1747565]
assert gamma(5,3,"conic")==[200163736700928,364518346447665,146047420758028,6834631670127]

# Each transformed gamma entry has q-degree <=21: the degree of a full
# flag count; every first-flat term, including its m factors, has degree
# <=i*(7-i). Thus D has degree <=84 in q. Newton-expand each t coefficient.
for family,q0 in [("slices",2),("conic",5)]:
    values=[transformed(q,family) for q in range(q0,q0+86)]
    bad=[]
    degrees=[]
    constants=values[0]
    for j,col in enumerate(zip(*values)):
        v=list(col)
        newton=[]
        while v:
            newton.append(v[0])
            v=[b-a for a,b in zip(v,v[1:])]
        assert newton[85]==0
        degrees.append(max((k for k,a in enumerate(newton) if a),default=-1))
        bad.extend((j,k) for k,a in enumerate(newton) if a<0)
    print(family,"q0",q0,"degrees by t coefficient",degrees,
          "negative Newton coefficients",len(bad),"first",bad[:20],
          "constant Newton row",constants)
    if not bad and min(constants)>0:
        print("CERTIFIED: D>0 for every integer q >= q0 and every real admissible m.")
```
