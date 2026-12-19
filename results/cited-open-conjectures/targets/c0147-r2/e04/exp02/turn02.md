```python
from collections import Counter

def factors(mu, nu, k):
    cells = lambda s: {(i,j) for i,w in enumerate(s,1) for j in range(1,w+1)}
    M,V = cells(mu),cells(nu)
    R,C = map(set, zip(*(M-V))) if M != V else (set(),set())
    e = Counter()
    for shape,S,sign in ((mu,M,1),(nu,V,-1)):
        for i,j in S:
            a = shape[i-1]-j
            l = sum(w>=j for w in shape[i:])
            d = a+1+k*l if i in R and j not in C else a+k*(l+1)
            e[d] += sign
    v = sum(j-1 for i,j in V)
    e.update(k*i-j+1 for i,j in V)
    assert sum(e.values()) == sum(mu)
    e.pop(1,None)  # [1]_q = 1
    return v,Counter({d:b for d,b in e.items() if b})

def examine(mu,k,far):
    if far:
        base = mu[1:]+(0,)
        moves = [i for i in range(1,len(mu)) if base[i]<mu[i]]
        step = 1
    else:
        base = (k,)+mu[1:]
        moves = [i for i in range(1,len(mu)) if base[i]>(base+(0,))[i+1]]
        step = -1
    vs = [base]+[tuple(x+step*(j==i) for j,x in enumerate(base)) for i in moves]
    data = [factors(mu,s,k) for s in vs]
    keys = set().union(*(e for _,e in data))
    common = Counter({d:min(e[d] for _,e in data) for d in keys})
    print("mu,k,far:", mu,k,far, "common denominator:",
          sorted((-common).elements()))
    print("residuals (baseline first) as (nu, shift, bracket lengths):")
    for s,(v,e) in zip(vs,data):
        print(s,v,sorted((e-common).elements()))
    v0,e0 = data[0]
    for i,(v,e) in zip(moves,data[1:]):
        a,b = sorted((e-e0).elements()),sorted((e0-e).elements())
        width = max(len(a),len(b))
        A,B = [1]*(width-len(a))+a,[1]*(width-len(b))+b
        print("row",i+1,"pair numerator/denominator",a,b,
              "direct bracket domination:", v<=v0 and all(x>=y for x,y in zip(A,B)))

for k in (7,):
    for mu in ((k+2,k,k-1),(k+2,k,2,1),(k+2,k,k-1,1),
               (k+2,k,k-1,2),(2*k+1,k,k,2,1)):
        examine(mu,k,False)
for N in (3,12,24):
    examine((N,3,3,2,1),3,True)
```
