```python
from functools import cache
from itertools import product
from math import comb

@cache
def gb(a,b,q):
    if b == 0 or a == b:
        return 1
    return gb(a-1,b-1,q) + q**b * gb(a-1,b,q)

@cache
def gamma(q,m,n=None):
    c = 2 if n is None else 3
    us = [(i,) for i in range(min(m,6)+1)] if c == 2 else list(product(range(3),repeat=2))
    states = [(0,us[0])] + sorted(((d,u) for u in us[1:] for d in range(c+1)
                                   if d+sum(u)<7),key=lambda s:s[0]+sum(s[1]))
    ranks = [d+sum(u) for d,u in states]+[7]
    top = len(states)
    rows = []
    for i,(d,u) in enumerate(states):
        row = [(top,7-ranks[i],1)]
        for j in range(i+1,top):
            e,v = states[j]
            if e<d or any(a>b for a,b in zip(u,v)):
                continue
            if c==2:
                w = comb(m-u[0],v[0]-u[0])
            else:
                w = (m if (u[0],v[0])==(0,1) else 1)*(n if (u[1],v[1])==(0,1) else 1)
            w *= gb(c-d,e-d,q)*q**((c-e)*(sum(v)-sum(u)))
            row.append((j,ranks[j]-ranks[i],w))
        rows.append(row)

    # Z_x=(zeta^rev)^sgn, Z=zeta^sgn, K=Z_x^{-1} Z.
    # Definition 2.4 gives ((x Z_x-Z)/(x-1)) H* = Z_x.
    def H(x):
        B = [(-1)**k*sum(x**l for l in range(k+1)) for k in range(8)]
        h = [0]*top+[1]
        for i in reversed(range(top)):
            h[i] = (-x)**(7-ranks[i])-sum(w*B[k]*h[j] for j,k,w in rows[i])
        return h[0]
    a,d = H(0),-H(-1)
    s,t = H(1)-64*a-d,H(-2)-a+8*d
    b,r = divmod(s-t,18)
    cc,rr = divmod(s-16*b,4)
    assert not (r or rr)
    g = (a,b,cc,d)
    assert H(3) == sum(v*3**k*4**(6-2*k) for k,v in enumerate(g))
    return g

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def diff(v):
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

@cache
def pencils(q):
    return [(u,v-u,w-2*v+u) for u,v,w in
            zip(gamma(q,2,2),gamma(q,2,3),gamma(q,3,3))]

def P(q,m,n):
    i,j=m-2,n-2
    return tuple(u+v*(i+j)+w*i*j for u,v,w in pencils(q))

@cache
def planes(q):
    return [diff(list(col)) for col in zip(*(gamma(q,m) for m in range(5,12)))]

def A(q,m):
    return tuple(sum(a*comb(m-5,i) for i,a in enumerate(col)) for col in planes(q))

def certify(name,shape,func):
    keys=list(product(*(range(n) for n in shape)))
    table={k:disc(func(*k)) for k in keys}
    zero=keys[0]
    bad=next((k for k in keys if table[k]<=0),None)
    if bad is not None:
        print(name,"nonpositive grid point",bad,func(*bad),table[bad],flush=True)
    for axis,n in enumerate(shape):
        for k in keys:
            if k[axis]:
                continue
            line=[k[:axis]+(j,)+k[axis+1:] for j in range(n)]
            for t,v in zip(line,diff([table[t] for t in line])):
                table[t]=v
    nz=[k for k in keys if table[k]]
    neg=[k for k in nz if table[k]<0]
    print(name,"origin",table[zero],"degrees",
          tuple(max(k[j] for k in nz) for j in range(len(shape))),
          "positive/zero/negative",(len(nz)-len(neg),len(keys)-len(nz),len(neg)),
          "first negative Newton term", (neg[0],table[neg[0]]) if neg else None,flush=True)

for q,m,n in [(2,2,3),(3,3,4),(2,5,None),(3,12,None)]:
    g=gamma(q,m,n)
    assert g==(A(q,m) if n is None else P(q,m,n))
    print("sample",q,m,n,"gamma",g,"disc",disc(g),flush=True)

# Degree bounds in q: projection increases contribute <= c*max(sum(u)),
# and Gaussian factors contribute <= binom(c,2) along a chain.
certify("pencil boundary (2+i,2,3+i)",(65,),lambda i:P(2+i,2,3+i))
certify("pencil (2+i,2+j,2+k)",(61,5,5),lambda i,j,k:P(2+i,2+j,2+k))
certify("plane (2+i,5+j)",(53,25),lambda i,j:A(2+i,5+j))
```
