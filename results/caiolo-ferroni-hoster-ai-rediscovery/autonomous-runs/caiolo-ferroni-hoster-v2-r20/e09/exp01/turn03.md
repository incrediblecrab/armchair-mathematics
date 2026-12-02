```python
from itertools import product

def compact(q,y,n,L,I):
    u,v,h = n-1,L-1,I-n-L+1
    b = q*q-q+y-1
    A = (q**3*(q**4-q+y-1)+int(y==0))*h
    P = q**7*v+(q**3*(q+1)-int(y<2))*h
    T = q**7*u+q**3*(q*q+y-1)*v+(q**5+q**4+y-1)*h
    R = q**3*(q**3+b)*u+(q*b+int(y==0))*v+q*(q**5+q**4+b)*h
    C = (q+1)*(q**5+q**3*u+q*(q**4+1)*v+q*h)-int(y<2)*v
    return (A,A+P,A+T,A+R,A+P+R+C),(A,P+T+R,C)

def PG(q,d):
    for i in range(d):
        for tail in product(range(q),repeat=d-i-1):
            yield (0,)*i+(1,)+tail

def actual(q,X,y):
    # Intersect actual column sets with every ambient hyperplane, then close
    # under meets. No graph-map counts or quotient incidence data are used.
    cols = [k+(0,0,0) for k in list(PG(q,2))[:y]]
    cols += [k+p for k in product(range(q),repeat=2) for p in X]
    masks = {(1<<len(cols))-1}
    for normal in PG(q,5):
        cut = sum(1<<i for i,p in enumerate(cols)
                  if sum(a*b for a,b in zip(p,normal))%q==0)
        masks.update([cut & m for m in masks])
    masks = sorted(masks,key=int.bit_count)
    rk,mu,H = [],[],[]
    for j,m in enumerate(masks):
        below = [i for i in range(j) if masks[i]&m == masks[i]]
        r = 1+max((rk[i] for i in below),default=-1)
        rk.append(r)
        sums = {i:[0]*(r-rk[i]) for i in below}
        for v in below:
            for i,c in mu[v].items():
                sums[i][rk[v]-rk[i]] += c
        mu.append({j:1,**{i:-sum(seq) for i,seq in sums.items()}})
        if not below:
            H.append([1])
            continue
        poly = [0]*r
        for i,seq in sums.items():
            sign = (-1)**(len(seq)+1)
            prefix = 0
            for t,c in enumerate(seq):
                prefix += c
                for a,ha in enumerate(H[i]):
                    poly[a+t] += sign*prefix*ha
        H.append(poly)
    top = mu[-1]
    W = [abs(top[0])]
    for k in (1,2,3):
        W.append(sum(abs(mu[i][0]*top[i]) for i in top if rk[i]==k))
    W.append(sum(abs(mu[i][0]*c*top[j]) for j in top if rk[j]==3
                 for i,c in mu[j].items() if rk[i]==1))
    return len(cols),len(masks),tuple(W),H[-1]

# A full quotient infinity line and two affine points over F_3.
q = 3
X = [p for p in PG(q,3) if p[2]==0]+[(0,0,1),(1,1,1)]
sizes = [sum(sum(a*b for a,b in zip(p,line))%q==0 for p in X)
         for line in PG(q,3)]
sizes = [s for s in sizes if s>=2]
n,L,I = len(X),len(sizes),sum(sizes)
for y in range(5):
    N,F,W,H = actual(q,X,y)
    expected,(A,B,C) = compact(q,y,n,L,I)
    assert W==expected and H==[A,4*A+B,6*A+2*B+C,4*A+B,A]
    print("q,y,n,L,I,columns,flats:",q,y,n,L,I,N,F,
          "gamma:",(A,B,C),"Delta:",B*B-4*A*C,"flag gap:",W[1]*W[3]-A*W[4])
```
